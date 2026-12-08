"""Nine stylised multi-pathway clinical & SRE guideline scenarios for DeCAF v0.7.0 evaluation.

Includes 8 clinical guideline scenarios (sepsis resuscitation, pulmonary embolism,
perioperative anticoagulation/analgesia, acute stroke, KCl/hemolysis/eGFR-drop/spironolactone,
upper GI bleed with DAPT, blood-glucose MISSING-gap insulin titration, and severe CAP) plus
1 non-medical SRE incident-response scenario, each with a replayable MoveEvent history.
"""

from __future__ import annotations

from collections.abc import Callable, Iterable, Mapping
from dataclasses import dataclass
from fractions import Fraction

from decaf import (
    ComparisonPredicate,
    CompositeTemplate,
    DeCAF,
    EntryMetadata,
    HubTemplate,
    MoveEvent,
    RecordScope,
    RecordTemplate,
    add_choice_option,
    add_composite,
    add_entry,
    add_hub_gate,
    add_missing_gap,
    add_record,
    add_record_gate,
    add_reply,
    add_supersede,
    apply_move,
    confirm_inquiry,
    open_inquiry,
)


@dataclass(frozen=True, slots=True)
class ClinicalScenario:
    name: str
    framework: DeCAF
    target: str
    boolean_only: bool


@dataclass(frozen=True, slots=True)
class ClinicalScenarioHistory:
    name: str
    events: tuple[MoveEvent, ...]
    target: str
    boolean_only: bool


class _Rec:
    """Thin recorder collecting exact MoveEvents while building a DeCAF v0.7.0 scenario."""

    def __init__(self) -> None:
        self.fw = DeCAF()
        self.events: list[MoveEvent] = []

    def _emit(self, kind: str, payload: Mapping[str, object]) -> None:
        ev = MoveEvent(kind, payload)
        self.fw = apply_move(self.fw, ev)
        self.events.append(ev)

    def record(
        self, rid: str, *, variable: str | None = None, subject: str | None = None
    ) -> None:
        self._emit("record", {"record_id": rid, "variable": variable, "subject": subject})

    def entry(
        self,
        rid: str,
        eid: str,
        *,
        value: object = True,
        rank: int | Fraction = 100,
        metadata: object = None,
    ) -> None:
        self._emit(
            "entry",
            {
                "record_id": rid,
                "entry_id": eid,
                "value": value,
                "rank": rank,
                "metadata": metadata,
            },
        )

    def supersede(
        self,
        rid: str,
        bar_id: str,
        eid: str,
        *,
        value: object = True,
        bar_rank: int | Fraction = 150,
        entry_rank: int | Fraction = 200,
        scheme: str = "newer_measurement",
    ) -> None:
        self._emit(
            "supersede",
            {
                "record_id": rid,
                "bar_id": bar_id,
                "entry_id": eid,
                "value": value,
                "bar_rank": bar_rank,
                "entry_rank": entry_rank,
                "scheme": scheme,
            },
        )

    def missing_gap(self, rid: str, gap_id: str, *, rank: int | Fraction = 150) -> None:
        self._emit("missing_gap", {"record_id": rid, "gap_id": gap_id, "rank": rank})

    def open_inquiry(
        self,
        rid: str,
        inq_id: str,
        *,
        value: object = True,
        rank: int | Fraction = 100,
        supersede_bar_id: str | None = None,
        bar_rank: int | Fraction | None = None,
    ) -> None:
        self._emit(
            "open_inquiry",
            {
                "record_id": rid,
                "inquiry_id": inq_id,
                "value": value,
                "rank": rank,
                "supersede_bar_id": supersede_bar_id,
                "bar_rank": bar_rank,
            },
        )

    def confirm_inquiry(
        self, rid: str, inq_id: str, confirm_id: str, *, value: object = None
    ) -> None:
        self._emit(
            "confirm_inquiry",
            {
                "record_id": rid,
                "inquiry_id": inq_id,
                "confirm_id": confirm_id,
                "value": value,
            },
        )

    def rg(
        self,
        gid: str,
        rid: str,
        clf: Callable[..., object],
        *,
        scope: RecordScope = RecordScope.ACTIVE,
        template: RecordTemplate = RecordTemplate.ALL,
        require_complete: bool = False,
        purpose: str = "",
    ) -> None:
        self._emit(
            "record_gate",
            {
                "gate_id": gid,
                "record_id": rid,
                "scope": scope.value,
                "template": template.value,
                "classifier": clf,
                "require_complete": require_complete,
                "purpose": purpose,
                "matcher_spec": clf,
            },
        )

    def bool_rec(self, rid: str, eid: str, gid: str, *, val: bool = True) -> None:
        self.record(rid)
        self.entry(rid, eid, value=val, rank=100)
        self.rg(gid, rid, ComparisonPredicate("value", "==", True))

    def comp(
        self,
        gid: str,
        template: CompositeTemplate,
        inputs: tuple[str, ...],
        *,
        weights: Mapping[str, int | float | Fraction] = (),  # type: ignore[assignment]
        threshold: int | float | Fraction | None = None,
    ) -> None:
        self._emit(
            "composite",
            {
                "gate_id": gid,
                "template": template.value,
                "inputs": inputs,
                "weights": dict(weights) if isinstance(weights, Mapping) else {},
                "threshold": threshold,
            },
        )

    def hub(self, hid: str, *opts: str, hub_type: str = "action_choice") -> None:
        for opt in opts:
            self._emit(
                "choice_option", {"hub_id": hid, "option_id": opt, "hub_type": hub_type}
            )

    def hg(
        self,
        gid: str,
        hid: str,
        target: str,
        beta: Mapping[str, bool] | None = None,
        *,
        template: HubTemplate = HubTemplate.ALL,
        edge_kind: str = "attack",
    ) -> None:
        self._emit(
            "hub_gate",
            {
                "gate_id": gid,
                "source_hub": hid,
                "target_id": target,
                "template": template.value,
                "beta": dict(beta or {}),
                "edge_kind": edge_kind,
            },
        )

    def reply(
        self,
        arg: str,
        target: str | None = None,
        *,
        mutual: bool = False,
        reliances: Iterable[str] = (),
    ) -> None:
        self._emit(
            "reply",
            {
                "arg_id": arg,
                "target_id": target,
                "mutual": mutual,
                "reliances": tuple(reliances),
            },
        )

    def build(self, name: str, target: str, boolean_only: bool) -> ClinicalScenarioHistory:
        return ClinicalScenarioHistory(name, tuple(self.events), target, boolean_only)


def _sepsis_resuscitation() -> ClinicalScenarioHistory:
    r = _Rec()
    r.bool_rec("rec_rr", "e_rr", "rg_rr")
    r.bool_rec("rec_sbp", "e_sbp", "rg_sbp")
    r.bool_rec("rec_ams", "e_ams", "rg_ams")
    r.bool_rec("rec_allergy", "e_allergy", "rg_allergy")
    r.bool_rec("rec_aki", "e_aki", "rg_aki")
    r.record("rec_lactate", variable="serum_lactate", subject="pt_1")
    r.entry("rec_lactate", "e_lac_1", value=4.2, rank=100)
    r.supersede("rec_lactate", "s_lac", "e_lac_2", value=1.6, bar_rank=150, entry_rank=200)
    r.reply("hemolyzed_lac2", "e_lac_2")
    r.rg("rg_lac_high", "rec_lactate", ComparisonPredicate("value", ">", 3.5))
    r.comp("cg_qsofa", CompositeTemplate.AT_LEAST, ("rg_rr", "rg_sbp", "rg_ams"), threshold=2)

    r.hub("H_abx", "pip_tazo", "meropenem", "aztreonam")
    r.reply("allergy_contra", "pip_tazo", reliances=("rg_allergy",))
    r.reply("renal_warn", "meropenem", reliances=("rg_aki",))
    r.reply("renal_adjust", "renal_warn")
    r.hub("H_hemo", "crystalloid", "norepinephrine")
    r.hg("g_abx_hemo", "H_abx", "crystalloid", {"pip_tazo": False, "meropenem": True, "aztreonam": False})

    r.reply("icu_escalation")
    r.reply("m_icu_lac", "icu_escalation", reliances=("rg_lac_high",))
    r.hg(
        "g_hemo_cryst",
        "H_hemo",
        "m_icu_lac",
        {"crystalloid": True, "norepinephrine": False},
        edge_kind="reliance",
    )
    r.hg("g_hemo_norepi", "H_hemo", "icu_escalation", {"crystalloid": False, "norepinephrine": True})
    r.reply("start_abx_1h")
    r.reply("m_sepsis", "start_abx_1h", reliances=("cg_qsofa",))
    return r.build("sepsis_resuscitation", "icu_escalation", False)


def _kcl_hemolysis_renal() -> ClinicalScenarioHistory:
    r = _Rec()
    r.record("rec_k", variable="serum_potassium", subject="pt_1")
    r.entry("rec_k", "e_k1", value=3.8, rank=50)
    r.supersede("rec_k", "s_k1", "e_k2", value=3.1, bar_rank=75, entry_rank=100)
    r.supersede("rec_k", "s_k2", "e_k3", value=6.4, bar_rank=125, entry_rank=150)
    r.reply("atk_hemolyzed", "e_k3")
    r.rg("rg_k_low", "rec_k", ComparisonPredicate("value", "<", 3.5))

    r.record("rec_egfr", variable="egfr", subject="pt_1")
    r.entry("rec_egfr", "e_egfr_now", value=22, rank=100)
    r.supersede("rec_egfr", "s_egfr", "e_egfr_old", value=75, bar_rank=75, entry_rank=50)
    r.rg(
        "rg_egfr_hist_ok",
        "rec_egfr",
        ComparisonPredicate("value", ">=", 60),
        scope=RecordScope.HISTORY,
        template=RecordTemplate.ANY,
    )
    r.rg("rg_egfr_severe", "rec_egfr", ComparisonPredicate("value", "<", 30))
    r.comp("cg_egfr_drop", CompositeTemplate.ALL, ("rg_egfr_hist_ok", "rg_egfr_severe"))

    r.bool_rec("rec_spiro", "e_spiro", "rg_spiro")
    r.comp("cg_kcl_risk", CompositeTemplate.ALL, ("cg_egfr_drop", "rg_spiro"))

    r.hub("H_kcl", "opt_std_kcl", "opt_low_dose", "opt_withhold")
    r.reply("m_renal_std", "opt_std_kcl", reliances=("cg_egfr_drop",))
    r.reply("m_spiro_std", "opt_std_kcl", reliances=("rg_spiro",))
    r.reply("m_contra_low", "opt_low_dose", reliances=("cg_kcl_risk",))
    r.reply("post_order")
    r.hg(
        "g_withhold",
        "H_kcl",
        "post_order",
        {"opt_std_kcl": False, "opt_low_dose": False, "opt_withhold": True},
    )
    return r.build("kcl_hemolysis_renal", "post_order", True)


def _pulmonary_embolism() -> ClinicalScenarioHistory:
    r = _Rec()
    r.bool_rec("rec_dvt", "e_dvt", "rg_dvt")
    r.bool_rec("rec_hr", "e_hr", "rg_hr")
    r.bool_rec("rec_immob", "e_immob", "rg_immob")
    r.comp(
        "cg_wells",
        CompositeTemplate.WSUM,
        ("rg_dvt", "rg_hr", "rg_immob"),
        weights={"rg_dvt": 3, "rg_hr": 1.5, "rg_immob": 1.5},
        threshold=4.5,
    )
    r.bool_rec("rec_egfr_low", "e_egfr", "rg_egfr_low")
    r.hub("H_img", "ctpa", "vq_scan")
    r.reply("contrast_risk", "ctpa", reliances=("rg_egfr_low",))
    r.hub("H_ac", "lmwh", "ufh", "doac")
    r.reply("renal_lmwh", "lmwh", reliances=("rg_egfr_low",))
    r.reply("discharge_ed")
    r.reply("m_wells", "discharge_ed", reliances=("cg_wells",))
    r.hg("g_img_disch", "H_img", "discharge_ed", {"ctpa": True, "vq_scan": True})
    r.hg("g_ac_disch", "H_ac", "discharge_ed", {"lmwh": True, "ufh": True, "doac": False})
    return r.build("pulmonary_embolism", "discharge_ed", False)


def _perioperative_warfarin_analgesia() -> ClinicalScenarioHistory:
    r = _Rec()
    r.bool_rec("rec_open_bleed", "e_ob", "rg_ob")
    r.bool_rec("rec_lap_bleed", "e_lb", "rg_lb")
    r.hub("H_proc", "open_chole", "lap_chole", "abx_only")
    r.reply("perforation", "abx_only")
    r.reply("continue_warfarin")
    r.reply("m_open", "continue_warfarin", reliances=("rg_ob",))
    r.reply("m_lap", "continue_warfarin", reliances=("rg_lb",))
    r.hg(
        "g_open",
        "H_proc",
        "m_open",
        {"open_chole": True, "lap_chole": False, "abx_only": False},
        edge_kind="reliance",
    )
    r.hg(
        "g_lap",
        "H_proc",
        "m_lap",
        {"open_chole": False, "lap_chole": True, "abx_only": False},
        edge_kind="reliance",
    )
    # Coupled Analgesia + Anaesthesia -> same-day discharge
    r.hub("H_analg", "opioid", "nsaid")
    r.hub("H_anaes", "deep_sedation", "local_block")
    r.hg("g_c", "H_analg", "local_block", {"opioid": False, "nsaid": True})
    r.reply("same_day_discharge")
    r.hg("g_3", "H_analg", "same_day_discharge", {"opioid": True, "nsaid": False})
    r.hg("g_4", "H_anaes", "same_day_discharge", {"deep_sedation": True, "local_block": False})
    return r.build("perioperative_warfarin_analgesia", "same_day_discharge", True)


def _acute_stroke_thrombolysis() -> ClinicalScenarioHistory:
    r = _Rec()
    r.record("rec_onset", variable="symptom_onset_h", subject="pt_1")
    r.open_inquiry("rec_onset", "i_onset", value=2.5, rank=100)
    r.confirm_inquiry("rec_onset", "i_onset", "c_witness")
    r.rg("rg_window", "rec_onset", ComparisonPredicate("value", "<=", 4.5))
    r.record("rec_ct_bleed", variable="ct_hemorrhage", subject="pt_1")
    r.entry("rec_ct_bleed", "e_no_bleed", value=False, rank=100)
    r.rg("rg_bleed", "rec_ct_bleed", ComparisonPredicate("value", "==", True))
    r.comp("cg_tpa_ok", CompositeTemplate.ALL, ("rg_window",))
    r.hub("H_reperf", "iv_tpa", "thrombectomy", "antiplatelet")
    r.reply("bleed_blocks_tpa", "iv_tpa", reliances=("rg_bleed",))
    r.reply("bp_target_strict")
    r.reply("o_bp", "bp_target_strict")
    r.hg("g_tpa_bp", "H_reperf", "o_bp", {"iv_tpa": True, "thrombectomy": True, "antiplatelet": False})
    r.hg("g_ap_bp", "H_reperf", "bp_target_strict", {"iv_tpa": False, "thrombectomy": False, "antiplatelet": True})
    return r.build("acute_stroke_thrombolysis", "bp_target_strict", True)


def _upper_gi_bleed_dapt() -> ClinicalScenarioHistory:
    r = _Rec()
    r.record("rec_hb", variable="hemoglobin", subject="pt_1")
    r.entry("rec_hb", "e_hb1", value=9.8, rank=100)
    r.supersede("rec_hb", "s_hb", "e_hb2", value=6.8, bar_rank=150, entry_rank=200)
    r.rg("rg_hb_low", "rec_hb", ComparisonPredicate("value", "<", 7.0))
    r.bool_rec("rec_stent", "e_stent", "rg_recent_stent")
    r.hub("H_dapt", "hold_p2y12", "hold_both", "continue_dapt")
    r.reply("stent_thrombosis_risk", "hold_both", reliances=("rg_recent_stent",))
    r.reply("transfuse_rbc")
    r.reply("m_hb", "transfuse_rbc", reliances=("rg_hb_low",))
    r.reply("urgent_egd")
    r.hg("g_dapt_egd", "H_dapt", "urgent_egd", {"hold_p2y12": False, "hold_both": False, "continue_dapt": True})
    return r.build("upper_gi_bleed_dapt", "urgent_egd", True)


def _blood_glucose_missing_gap() -> ClinicalScenarioHistory:
    r = _Rec()
    r.record("rec_bg", variable="blood_glucose", subject="pt_1")
    r.entry("rec_bg", "e_bg1", value=115, rank=100)
    r.missing_gap("rec_bg", "gap_0200", rank=200)
    r.supersede("rec_bg", "s_bg", "e_bg2", value=145, bar_rank=250, entry_rank=300)
    pred = ComparisonPredicate("value", "<", 180)
    r.rg("rg_bg_act", "rec_bg", pred, scope=RecordScope.ACTIVE)
    r.rg("rg_bg_hist_strict", "rec_bg", pred, scope=RecordScope.HISTORY, require_complete=True)
    r.comp("cg_stable_bg", CompositeTemplate.ALL, ("rg_bg_act", "rg_bg_hist_strict"))
    r.reply("step_down_insulin")
    r.reply("req_stable", "step_down_insulin")
    r.reply("d_stable", "req_stable", reliances=("cg_stable_bg",))
    r.reply("atk_gap_irrel", "gap_0200")
    return r.build("blood_glucose_missing_gap", "step_down_insulin", True)


def _severe_cap_antibiotics() -> ClinicalScenarioHistory:
    r = _Rec()
    r.bool_rec("rec_mrsa", "e_mrsa", "rg_mrsa")
    r.bool_rec("rec_pseudo", "e_pseudo", "rg_pseudo", val=False)
    r.comp("cg_mdr", CompositeTemplate.ANY, ("rg_mrsa", "rg_pseudo"))
    r.hub("H_cap", "ceftriaxone_azithro", "vanc_cefepime", "linezolid_cefepime")
    r.reply("mrsa_blocks_std", "ceftriaxone_azithro", reliances=("cg_mdr",))
    r.reply("monitor_trough")
    r.reply("m_vanc_trough", "monitor_trough")
    r.hg("g_vanc", "H_cap", "m_vanc_trough", {"ceftriaxone_azithro": False, "vanc_cefepime": True, "linezolid_cefepime": False})
    return r.build("severe_cap_antibiotics", "monitor_trough", True)


def _sre_incident_rollback() -> ClinicalScenarioHistory:
    """Non-medical SRE incident scenario: p99 latency spike + canary rollback choice."""
    r = _Rec()
    r.record("rec_p99", variable="p99_latency_ms", subject="checkout_svc")
    r.entry(
        "rec_p99",
        "e_p99_1",
        value=120,
        rank=100,
        metadata=EntryMetadata(source_kind="prometheus", source_ref="prom#1"),
    )
    r.supersede("rec_p99", "s_p99", "e_p99_2", value=1850, bar_rank=150, entry_rank=200)
    r.rg("rg_slo_breach", "rec_p99", ComparisonPredicate("value", ">", 500))
    r.bool_rec("rec_err_rate", "e_err", "rg_err_high")
    r.comp("cg_sev1", CompositeTemplate.ALL, ("rg_slo_breach", "rg_err_high"))
    r.hub("H_mitigate", "rollback_deploy", "scale_out", "feature_flag_off")
    r.reply("scale_useless", "scale_out", reliances=("rg_err_high",))
    r.reply("keep_release_live")
    r.hg("g_rb", "H_mitigate", "keep_release_live", {"rollback_deploy": True, "scale_out": False, "feature_flag_off": True})
    r.reply("m_sev1", "keep_release_live", reliances=("cg_sev1",))
    return r.build("sre_incident_rollback", "keep_release_live", True)


def all_clinical_scenario_histories() -> tuple[ClinicalScenarioHistory, ...]:
    return (
        _sepsis_resuscitation(),
        _kcl_hemolysis_renal(),
        _pulmonary_embolism(),
        _perioperative_warfarin_analgesia(),
        _acute_stroke_thrombolysis(),
        _upper_gi_bleed_dapt(),
        _blood_glucose_missing_gap(),
        _severe_cap_antibiotics(),
        _sre_incident_rollback(),
    )


def all_clinical_scenarios() -> tuple[ClinicalScenario, ...]:
    out: list[ClinicalScenario] = []
    for h in all_clinical_scenario_histories():
        fw = DeCAF()
        for ev in h.events:
            fw = apply_move(fw, ev)
        out.append(ClinicalScenario(h.name, fw, h.target, h.boolean_only))
    return tuple(out)


# Keep direct helper imports referenced for clean lint.
_KEEP = (
    add_choice_option,
    add_composite,
    add_entry,
    add_hub_gate,
    add_missing_gap,
    add_record,
    add_record_gate,
    add_reply,
    add_supersede,
    confirm_inquiry,
    open_inquiry,
)
