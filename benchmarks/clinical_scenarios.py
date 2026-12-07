"""Eight stylised multi-pathway clinical guideline scenarios for DeCAF evaluation.

These author-authored frameworks model multi-step clinical guidelines (sepsis,
pulmonary embolism, perioperative anticoagulation/analgesia, acute stroke, AKI
nephrotoxin audit, upper GI bleed with DAPT, heart failure with hyperkalaemia,
and severe CAP) to measure conditioning-set complexity and solver timings on
structured, domain-motivated graphs. They are not empirical clinician datasets
or clinical guidance.
"""

from __future__ import annotations

from collections.abc import Callable
from dataclasses import dataclass

from decaf import (
    DeCAF,
    DependencyTemplate,
    Gate,
    HubTemplate,
    MoveEvent,
    add_dependency,
    add_gate,
    add_option,
    add_reply,
    add_rival,
)


@dataclass(frozen=True, slots=True)
class ClinicalScenario:
    name: str
    framework: DeCAF
    target: str
    boolean_only: bool


def _choice_hub(fw: DeCAF, hub_id: str, *opts: str, hub_type: str = "action_choice") -> DeCAF:
    for i, opt in enumerate(opts):
        fw = add_option(
            fw,
            hub_id,
            opt,
            hub_type=hub_type,
            exhaustiveness_id=f"eps_{hub_id}" if i == 1 else None,
        )
    return fw


def scenario_sepsis_resuscitation() -> ClinicalScenario:
    """qSOFA threshold + rival lactate + empiric antibiotic choice + fluid/vasopressor."""
    fw = DeCAF()
    for hid, arg in (
        ("H_rr", "rr_high"),
        ("H_sbp", "sbp_low"),
        ("H_ams", "altered_mentation"),
        ("H_allergy", "penicillin_anaphylaxis"),
        ("H_aki", "egfr_28"),
        ("H_source", "abdominal_source"),
        ("H_iv_access", "central_line"),
    ):
        fw = add_dependency(fw, hid, arg, "fact_claim")
    fw = add_dependency(fw, "H_lactate", "lactate_4_2", "fact_claim")
    fw = add_rival(fw, "H_lactate", "lactate_1_6", False, exhaustiveness_id="eps_lactate")
    fw = add_reply(fw, "hemolysed_sample", "lactate_4_2", mutual=True)

    # Derived sepsis risk via qSOFA >= 2
    fw = add_dependency(fw, "H_sepsis", "sepsis_risk", "diagnosis")
    fw = add_gate(
        fw,
        "g_qsofa",
        "sepsis_risk",
        "reliance",
        Gate("g_qsofa", DependencyTemplate.AT_LEAST, dependencies=("H_rr", "H_sbp", "H_ams"), threshold=2),
    )

    # Empiric antibiotic choice hub (3 options)
    fw = _choice_hub(fw, "H_abx", "pip_tazo", "meropenem", "aztreonam_metro")
    fw = add_reply(fw, "allergy_contra", "pip_tazo", reliances=("H_allergy",))
    fw = add_reply(fw, "renal_dose_warn", "meropenem", reliances=("H_aki",))
    fw = add_reply(fw, "renal_dose_adjust", "renal_dose_warn")

    # Haemodynamic support hub (2 options)
    fw = _choice_hub(fw, "H_hemo", "crystalloid_bolus", "norepinephrine")
    fw = add_reply(fw, "needs_pressors_access", "norepinephrine", reliances=("H_iv_access",))

    # Downstream orders
    for order in ("start_abx_1h", "draw_blood_cultures", "icu_escalation", "monitor_renal"):
        fw = add_reply(fw, order)
    fw = add_reply(fw, "sepsis_bundle_req", "start_abx_1h", reliances=("H_sepsis",))
    fw = add_gate(
        fw,
        "g_abx_active",
        "draw_blood_cultures",
        "reliance",
        Gate("g_abx_active", HubTemplate.PRESENCE, "H_abx"),
    )
    fw = add_gate(
        fw,
        "g_abx_renal",
        "monitor_renal",
        "reliance",
        Gate("g_abx_renal", HubTemplate.ALL, "H_abx", {"pip_tazo": True, "meropenem": True, "aztreonam_metro": True}),
    )
    fw = add_gate(
        fw,
        "g_icu_hemo",
        "icu_escalation",
        "reliance",
        Gate("g_icu_hemo", HubTemplate.ALL, "H_hemo", {"crystalloid_bolus": "H_lactate", "norepinephrine": True}),
    )
    fw = add_gate(
        fw,
        "g_abx_to_hemo",
        "crystalloid_bolus",
        "attack",
        Gate("g_abx_to_hemo", HubTemplate.ALL, "H_abx", {"pip_tazo": False, "meropenem": True, "aztreonam_metro": False}),
    )
    fw = add_gate(
        fw,
        "g_abx_to_icu",
        "icu_escalation",
        "attack",
        Gate("g_abx_to_icu", HubTemplate.ALL, "H_abx", {"pip_tazo": False, "meropenem": False, "aztreonam_metro": True}),
    )
    return ClinicalScenario("Sepsis resuscitation", fw, "icu_escalation", boolean_only=False)


def scenario_pe_workup() -> ClinicalScenario:
    """Wells WSUM score + CTPA vs V/Q imaging + contrast AKI + anticoagulation."""
    fw = DeCAF()
    for hid, arg in (
        ("H_dvt", "dvt_signs"),
        ("H_hr", "hr_over_100"),
        ("H_immob", "recent_surgery"),
        ("H_egfr", "egfr_24"),
        ("H_policy", "contrast_policy"),
        ("H_bleed", "active_bleed"),
        ("H_rota", "vq_available"),
    ):
        fw = add_dependency(fw, hid, arg, "fact_claim")
    fw = add_dependency(fw, "H_wells", "pe_likely", "diagnosis")
    fw = add_gate(
        fw,
        "g_wells",
        "pe_likely",
        "reliance",
        Gate(
            "g_wells",
            DependencyTemplate.WSUM,
            dependencies=("H_dvt", "H_hr", "H_immob"),
            weights={"H_dvt": 3.0, "H_hr": 1.5, "H_immob": 1.5},
            threshold=4.5,
        ),
    )

    fw = _choice_hub(fw, "H_img", "ctpa", "vq_scan", "leg_us")
    fw = add_reply(fw, "contrast_contra", "ctpa", reliances=("H_egfr", "H_policy"))
    fw = add_reply(fw, "vq_hours", "vq_scan")
    fw = add_reply(fw, "on_call_vq", "vq_hours", reliances=("H_rota",))
    fw = add_reply(fw, "low_sens_us", "leg_us")

    fw = _choice_hub(fw, "H_anticoag", "lmwh", "ufh", "ivc_filter")
    fw = add_reply(fw, "lmwh_renal", "lmwh", reliances=("H_egfr",))
    fw = add_reply(fw, "bleed_contra_ufh", "ufh", reliances=("H_bleed",), mutual=True)

    fw = add_reply(fw, "iv_prehydration")
    fw = add_reply(fw, "anticoag_order")
    fw = add_reply(fw, "pe_pathway")
    fw = add_reply(fw, "pathway_req", "pe_pathway", reliances=("H_wells",))
    fw = add_gate(
        fw,
        "g_hydr",
        "iv_prehydration",
        "reliance",
        Gate("g_hydr", HubTemplate.ALL, "H_img", {"ctpa": True, "vq_scan": False, "leg_us": False}),
    )
    fw = add_gate(
        fw,
        "g_ac_active",
        "anticoag_order",
        "reliance",
        Gate("g_ac_active", HubTemplate.ALL, "H_anticoag", {"lmwh": True, "ufh": True, "ivc_filter": False}),
    )
    fw = add_gate(
        fw,
        "g_img_to_ac",
        "ivc_filter",
        "attack",
        Gate("g_img_to_ac", HubTemplate.ALL, "H_img", {"ctpa": False, "vq_scan": True, "leg_us": False}),
    )
    return ClinicalScenario("PE workup & anticoag.", fw, "iv_prehydration", boolean_only=False)


def scenario_perioperative_bundle() -> ClinicalScenario:
    """Cholecystectomy hub + warfarin hold + analgesia/anaesthesia reconvergent discharge."""
    fw = DeCAF()
    for hid, arg in (
        ("H_perf", "gallbladder_perforation"),
        ("H_b1", "open_bleed_risk"),
        ("H_b2", "lap_bleed_risk"),
        ("H_inr", "inr_3_4"),
        ("H_bp", "bp_190_110"),
    ):
        fw = add_dependency(fw, hid, arg, "fact_claim")
    fw = _choice_hub(fw, "H_surg", "open_chole", "lap_chole", "abx_only")
    fw = add_reply(fw, "perf_rules_out_abx", "abx_only", reliances=("H_perf",))

    fw = _choice_hub(fw, "H_analg", "opioid", "nsaid")
    fw = _choice_hub(fw, "H_anaes", "deep_sedation", "local_block")
    fw = add_gate(
        fw,
        "g_nsaid_block",
        "local_block",
        "attack",
        Gate("g_nsaid_block", HubTemplate.ALL, "H_analg", {"opioid": False, "nsaid": True}),
    )

    fw = add_reply(fw, "continue_warfarin")
    fw = add_reply(fw, "same_day_discharge")
    fw = add_reply(fw, "bp_blocks_dc", "same_day_discharge", reliances=("H_bp",))
    fw = add_reply(fw, "hydral_bolus", "bp_blocks_dc")

    fw = add_gate(
        fw,
        "g_bleed",
        "continue_warfarin",
        "attack",
        Gate("g_bleed", HubTemplate.ALL, "H_surg", {"open_chole": "H_b1", "lap_chole": "H_b2", "abx_only": False}),
    )
    fw = add_gate(
        fw,
        "g_opioid_dc",
        "same_day_discharge",
        "attack",
        Gate("g_opioid_dc", HubTemplate.ALL, "H_analg", {"opioid": True, "nsaid": False}),
    )
    fw = add_gate(
        fw,
        "g_sed_dc",
        "same_day_discharge",
        "attack",
        Gate("g_sed_dc", HubTemplate.ALL, "H_anaes", {"deep_sedation": True, "local_block": False}),
    )
    fw = add_gate(
        fw,
        "g_surg_bolus",
        "hydral_bolus",
        "attack",
        Gate("g_surg_bolus", HubTemplate.ALL, "H_surg", {"open_chole": True, "lap_chole": False, "abx_only": False}),
    )
    fw = add_gate(
        fw,
        "g_surg_dc",
        "same_day_discharge",
        "attack",
        Gate("g_surg_dc", HubTemplate.ALL, "H_surg", {"open_chole": True, "lap_chole": True, "abx_only": False}),
    )
    return ClinicalScenario("Perioperative bundle", fw, "same_day_discharge", boolean_only=True)


def scenario_acute_stroke() -> ClinicalScenario:
    """Rival onset times + reperfusion hub + BP target hub + ICU monitoring."""
    fw = DeCAF()
    for hid, arg in (
        ("H_lvo", "large_vessel_occlusion"),
        ("H_ich", "no_hemorrhage_ct"),
        ("H_bp_hi", "bp_195_110"),
        ("H_doac", "apixaban_4h"),
    ):
        fw = add_dependency(fw, hid, arg, "fact_claim")
    fw = add_dependency(fw, "H_window", "onset_2h", "fact_claim")
    fw = add_rival(fw, "H_window", "onset_6h", False, exhaustiveness_id="eps_window")

    fw = _choice_hub(fw, "H_reperf", "iv_tpa", "thrombectomy", "conservative")
    fw = add_reply(fw, "doac_blocks_tpa", "iv_tpa", reliances=("H_doac",))
    fw = add_reply(fw, "lvo_needed_evt", "thrombectomy", reliances=("H_lvo", "H_ich"))
    fw = add_reply(fw, "no_lvo_no_cons", "conservative", reliances=("H_lvo",))

    fw = _choice_hub(fw, "H_bp_plan", "strict_bp_140", "permissive_bp_180")
    fw = add_gate(
        fw,
        "g_evt_bp",
        "permissive_bp_180",
        "attack",
        Gate("g_evt_bp", HubTemplate.ALL, "H_reperf", {"iv_tpa": True, "thrombectomy": True, "conservative": False}),
    )

    fw = add_reply(fw, "neuro_icu")
    fw = add_reply(fw, "hold_aspirin_24h")
    fw = add_gate(
        fw,
        "g_icu_reperf",
        "neuro_icu",
        "reliance",
        Gate("g_icu_reperf", HubTemplate.ALL, "H_reperf", {"iv_tpa": "H_window", "thrombectomy": True, "conservative": False}),
    )
    fw = add_gate(
        fw,
        "g_icu_bp",
        "neuro_icu",
        "reliance",
        Gate("g_icu_bp", HubTemplate.ALL, "H_bp_plan", {"strict_bp_140": True, "permissive_bp_180": False}),
    )
    fw = add_gate(
        fw,
        "g_asa_hold",
        "hold_aspirin_24h",
        "reliance",
        Gate("g_asa_hold", HubTemplate.ALL, "H_reperf", {"iv_tpa": True, "thrombectomy": True, "conservative": False}),
    )
    return ClinicalScenario("Acute stroke triage", fw, "neuro_icu", boolean_only=True)


def scenario_aki_nephrotoxin_audit() -> ClinicalScenario:
    """Rival eGFR labs + shared nephrotoxin reliances + local exceptions + imaging."""
    fw = DeCAF()
    fw = add_dependency(fw, "H_egfr", "egfr_22_lab1", "fact_claim")
    fw = add_rival(fw, "H_egfr", "egfr_68_lab2", False, exhaustiveness_id="eps_egfr")
    fw = add_dependency(fw, "H_k", "potassium_5_9", "fact_claim")
    fw = add_dependency(fw, "H_sepsis", "gram_neg_sepsis", "fact_claim")
    fw = add_dependency(fw, "H_policy", "aki_stage3_policy", "policy")

    orders = ("nsaid_order", "acei_order", "gentamicin_order", "ct_imaging", "k_binder")
    for order in orders:
        fw = add_reply(fw, order)
    fw = add_reply(fw, "m_nsaid", "nsaid_order", reliances=("H_egfr", "H_policy"))
    fw = add_reply(fw, "m_acei", "acei_order", reliances=("H_egfr", "H_k"))
    fw = add_reply(fw, "m_gent", "gentamicin_order", reliances=("H_egfr",))
    fw = add_reply(fw, "m_ct", "ct_imaging", reliances=("H_egfr",))
    fw = add_reply(fw, "non_contrast_ok", "m_ct")
    fw = add_reply(fw, "life_saving_gent", "m_gent", reliances=("H_sepsis",), mutual=True)

    fw = add_gate(
        fw,
        "g_both_bad",
        "k_binder",
        "reliance",
        Gate("g_both_bad", DependencyTemplate.DEP_ALL, dependencies=("H_egfr", "H_k")),
    )
    fw = _choice_hub(fw, "H_fluid", "isotonic_bicarb", "normal_saline")
    fw = add_reply(fw, "hyperchloremia_risk", "normal_saline", reliances=("H_egfr",))
    fw = add_reply(fw, "nephrology_consult")
    fw = add_gate(
        fw,
        "g_neph_ref",
        "nephrology_consult",
        "reliance",
        Gate("g_neph_ref", HubTemplate.PRESENCE, "H_fluid"),
    )
    return ClinicalScenario("AKI nephrotoxin audit", fw, "nephrology_consult", boolean_only=True)


def scenario_gi_bleed_dapt() -> ClinicalScenario:
    """Upper GI bleed + recent DES stent + endoscopy timing + antiplatelet hub."""
    fw = DeCAF()
    for hid, arg in (
        ("H_stent", "des_stent_3wk"),
        ("H_hb", "hb_6_8"),
        ("H_shock", "hr_120_sbp_85"),
        ("H_ppi", "iv_ppi_started"),
    ):
        fw = add_dependency(fw, hid, arg, "fact_claim")
    fw = add_dependency(fw, "H_forrest", "forrest_1a", "fact_claim")
    fw = add_rival(fw, "H_forrest", "forrest_2c", False, exhaustiveness_id="eps_forrest")

    fw = _choice_hub(fw, "H_endo", "urgent_endo_12h", "early_endo_24h")
    fw = add_reply(fw, "shock_rules_out_24h", "early_endo_24h", reliances=("H_shock",))

    fw = _choice_hub(fw, "H_dapt", "continue_dapt", "hold_p2y12_keep_asa", "hold_both_dapt")
    fw = add_reply(fw, "stent_thrombosis_risk", "hold_both_dapt", reliances=("H_stent",))
    fw = add_reply(fw, "severe_rebleed", "continue_dapt", reliances=("H_forrest",))

    fw = add_reply(fw, "cardiology_consult")
    fw = add_reply(fw, "transfuse_rbc")
    fw = add_reply(fw, "hb_req", "transfuse_rbc", reliances=("H_hb",))
    fw = add_gate(
        fw,
        "g_cardio_dapt",
        "cardiology_consult",
        "reliance",
        Gate("g_cardio_dapt", HubTemplate.ALL, "H_dapt", {"continue_dapt": False, "hold_p2y12_keep_asa": True, "hold_both_dapt": True}),
    )
    fw = add_gate(
        fw,
        "g_endo_to_dapt",
        "continue_dapt",
        "attack",
        Gate("g_endo_to_dapt", HubTemplate.ALL, "H_endo", {"urgent_endo_12h": True, "early_endo_24h": False}),
    )
    fw = add_gate(
        fw,
        "g_endo_cardio",
        "cardiology_consult",
        "reliance",
        Gate("g_endo_cardio", HubTemplate.ALL, "H_endo", {"urgent_endo_12h": True, "early_endo_24h": False}),
    )
    return ClinicalScenario("GI bleed & DAPT", fw, "cardiology_consult", boolean_only=True)


def scenario_heart_failure_hyperk() -> ClinicalScenario:
    """ADHF diuresis + RAAS/MRA choice + rival potassium + renal threshold."""
    fw = DeCAF()
    for hid, arg in (
        ("H_cong", "pulmonary_edema"),
        ("H_cr", "creatinine_rise"),
        ("H_sbp", "sbp_105"),
    ):
        fw = add_dependency(fw, hid, arg, "fact_claim")
    fw = add_dependency(fw, "H_k", "k_6_1_venous", "fact_claim")
    fw = add_rival(fw, "H_k", "k_4_8_abg", False, exhaustiveness_id="eps_k")

    fw = _choice_hub(fw, "H_diur", "iv_furosemide", "furosemide_plus_thiazide", "ultrafiltration")
    fw = add_reply(fw, "uf_invasiveness", "ultrafiltration", mutual=True)

    fw = _choice_hub(fw, "H_gdmt", "continue_raas", "halve_raas", "pause_raas_mra")
    fw = add_reply(fw, "hyperk_blocks_cont", "continue_raas", reliances=("H_k",))

    fw = add_reply(fw, "daily_electrolytes")
    fw = add_reply(fw, "telemetry_bed")
    fw = add_gate(
        fw,
        "g_elec_diur",
        "daily_electrolytes",
        "reliance",
        Gate("g_elec_diur", HubTemplate.ALL, "H_diur", {"iv_furosemide": True, "furosemide_plus_thiazide": True, "ultrafiltration": True}),
    )
    fw = add_gate(
        fw,
        "g_tele_k",
        "telemetry_bed",
        "reliance",
        Gate("g_tele_k", DependencyTemplate.DEP_ANY, dependencies=("H_k", "H_cong")),
    )
    fw = add_gate(
        fw,
        "g_diur_gdmt",
        "continue_raas",
        "attack",
        Gate("g_diur_gdmt", HubTemplate.ALL, "H_diur", {"iv_furosemide": False, "furosemide_plus_thiazide": True, "ultrafiltration": True}),
    )
    fw = add_gate(
        fw,
        "g_gdmt_tele",
        "telemetry_bed",
        "attack",
        Gate("g_gdmt_tele", HubTemplate.ALL, "H_gdmt", {"continue_raas": False, "halve_raas": False, "pause_raas_mra": False}),
    )
    return ClinicalScenario("Heart failure & hyper-K", fw, "daily_electrolytes", boolean_only=True)


def scenario_severe_cap() -> ClinicalScenario:
    """CURB-65 AT_LEAST + rival sputum/antigen + beta-lactam allergy + ICU pathway."""
    fw = DeCAF()
    for hid, arg in (
        ("H_conf", "confusion"),
        ("H_urea", "urea_high"),
        ("H_rr", "rr_32"),
        ("H_bp", "bp_88_55"),
        ("H_age", "age_74"),
        ("H_allergy", "delayed_rash"),
    ):
        fw = add_dependency(fw, hid, arg, "fact_claim")
    fw = add_dependency(fw, "H_micro", "legionella_pos", "fact_claim")
    fw = add_rival(fw, "H_micro", "pneumococcus_pos", False, exhaustiveness_id="eps_micro")

    fw = add_dependency(fw, "H_severe", "severe_cap", "diagnosis")
    fw = add_gate(
        fw,
        "g_curb65",
        "severe_cap",
        "reliance",
        Gate(
            "g_curb65",
            DependencyTemplate.AT_LEAST,
            dependencies=("H_conf", "H_urea", "H_rr", "H_bp", "H_age"),
            threshold=3,
        ),
    )

    fw = _choice_hub(fw, "H_regimen", "coamox_clarithro", "ceftriaxone_azithro", "levofloxacin")
    fw = add_reply(fw, "allergy_coamox", "coamox_clarithro", reliances=("H_allergy",))
    fw = add_reply(fw, "non_severe_rash_ok", "allergy_coamox")

    fw = add_reply(fw, "atypical_coverage")
    fw = add_reply(fw, "ward_discharge")
    fw = add_reply(fw, "severe_blocks_dc", "ward_discharge", reliances=("H_severe",))
    fw = add_gate(
        fw,
        "g_atypical",
        "atypical_coverage",
        "reliance",
        Gate("g_atypical", HubTemplate.ALL, "H_regimen", {"coamox_clarithro": True, "ceftriaxone_azithro": True, "levofloxacin": True}),
    )
    fw = add_gate(
        fw,
        "g_legionella_check",
        "ward_discharge",
        "attack",
        Gate("g_legionella_check", HubTemplate.ALL, "H_regimen", {"coamox_clarithro": "H_micro", "ceftriaxone_azithro": "H_micro", "levofloxacin": "H_micro"}),
    )
    return ClinicalScenario("Severe CAP (CURB-65)", fw, "atypical_coverage", boolean_only=False)


def all_clinical_scenarios() -> tuple[ClinicalScenario, ...]:
    return (
        scenario_sepsis_resuscitation(),
        scenario_pe_workup(),
        scenario_perioperative_bundle(),
        scenario_acute_stroke(),
        scenario_aki_nephrotoxin_audit(),
        scenario_gi_bleed_dapt(),
        scenario_heart_failure_hyperk(),
        scenario_severe_cap(),
    )


@dataclass(frozen=True, slots=True)
class RecordedMove:
    move_kind: str
    before: DeCAF
    after: DeCAF
    replay_fn: Callable[[], DeCAF]
    event: MoveEvent


def _to_move_event(kind: str, args: tuple[object, ...], kwargs: dict[str, object]) -> MoveEvent:
    if kind == "dependency":
        hub_id = str(args[0])
        arg_id = str(args[1])
        hub_type = str(args[2])
        return MoveEvent("dependency", arg_id, hub_id=hub_id, hub_type=hub_type)
    if kind == "rival":
        hub_id = str(args[0])
        arg_id = str(args[1])
        beta_value = bool(args[2])
        exh = kwargs.get("exhaustiveness_id", args[3] if len(args) > 3 else None)
        return MoveEvent(
            "rival",
            arg_id,
            hub_id=hub_id,
            beta_value=beta_value,
            exhaustiveness_id=None if exh is None else str(exh),
        )
    if kind == "option":
        hub_id = str(args[0])
        arg_id = str(args[1])
        hub_type_v = kwargs.get("hub_type", args[2] if len(args) > 2 else None)
        exh = kwargs.get("exhaustiveness_id", args[3] if len(args) > 3 else None)
        return MoveEvent(
            "option",
            arg_id,
            hub_id=hub_id,
            hub_type=None if hub_type_v is None else str(hub_type_v),
            exhaustiveness_id=None if exh is None else str(exh),
        )
    if kind == "reply":
        arg_id = str(args[0])
        target_v = kwargs.get("target_id", args[1] if len(args) > 1 else None)
        mutual_v = bool(kwargs.get("mutual", False))
        rels_v = kwargs.get("reliances", ())
        assert isinstance(rels_v, (tuple, list))
        arg_type_v = kwargs.get("arg_type")
        return MoveEvent(
            "reply",
            arg_id,
            target_id=None if target_v is None else str(target_v),
            mutual=mutual_v,
            reliances=tuple(str(r) for r in rels_v),
            arg_type=None if arg_type_v is None else str(arg_type_v),
        )
    if kind == "gate":
        gate_id = str(args[0])
        target_id = str(args[1])
        edge_kind = str(args[2])
        gate = args[3]
        assert isinstance(gate, Gate)
        return MoveEvent(
            "gate",
            gate_id,
            target_id=target_id,
            edge_kind="attack" if edge_kind == "attack" else "reliance",
            spec=gate,
        )
    raise ValueError(f"unsupported recorded move kind: {kind}")


def all_clinical_scenario_histories() -> tuple[tuple[ClinicalScenario, tuple[RecordedMove, ...]], ...]:
    """Replay each clinical scenario builder while recording every append-only move step."""
    global add_dependency, add_gate, add_option, add_reply, add_rival
    builders = (
        scenario_sepsis_resuscitation,
        scenario_pe_workup,
        scenario_perioperative_bundle,
        scenario_acute_stroke,
        scenario_aki_nephrotoxin_audit,
        scenario_gi_bleed_dapt,
        scenario_heart_failure_hyperk,
        scenario_severe_cap,
    )
    orig = (add_dependency, add_gate, add_option, add_reply, add_rival)
    out: list[tuple[ClinicalScenario, tuple[RecordedMove, ...]]] = []
    for builder in builders:
        steps: list[RecordedMove] = []

        def _wrap(
            kind: str, fn: Callable[..., DeCAF], log: list[RecordedMove] = steps
        ) -> Callable[..., DeCAF]:
            def wrapped(fw: DeCAF, *args: object, **kwargs: object) -> DeCAF:
                nxt = fn(fw, *args, **kwargs)
                log.append(
                    RecordedMove(
                        move_kind=kind,
                        before=fw,
                        after=nxt,
                        replay_fn=lambda f=fn, prev=fw, a=args, kw=kwargs: f(prev, *a, **kw),
                        event=_to_move_event(kind, args, dict(kwargs)),
                    )
                )
                return nxt

            return wrapped

        try:
            add_dependency = _wrap("dependency", orig[0])  # type: ignore[assignment]
            add_gate = _wrap("gate", orig[1])  # type: ignore[assignment]
            add_option = _wrap("option", orig[2])  # type: ignore[assignment]
            add_reply = _wrap("reply", orig[3])  # type: ignore[assignment]
            add_rival = _wrap("rival", orig[4])  # type: ignore[assignment]
            sc = builder()
        finally:
            add_dependency, add_gate, add_option, add_reply, add_rival = orig
        out.append((sc, tuple(steps)))
    return tuple(out)
