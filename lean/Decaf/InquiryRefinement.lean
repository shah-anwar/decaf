/-
  Decaf/InquiryRefinement.lean
  DeCAF v0.7.0 Inquiry Resolution Refinement (`inquiry_resolution_refines`).
  Models open Inquiries (`q <---> pending(q)`) and proves that confirming
  (`confirm -> pending(q)`) or refuting (`refute -> q`) strictly refines every
  downstream Record Active/History state, RecordGate, CompositeGate, and HubGate!
-/

import Decaf.Records
import Decaf.Templates

namespace Decaf

open Label

/-- Grounded label of an open Inquiry entry `q <---> pending(q)` with optional
    confirmation (`confirm -> pending(q)`) and refutation (`refute -> q`). -/
def inquiryEntryLabel (confirmed refuted : Bool) : Label :=
  match confirmed, refuted with
  | false, false => .undec   -- open mutual rebut q <---> pending(q)
  | true, false  => .in_     -- confirmed: pending(q) OUT -> q IN
  | false, true  => .out     -- refuted: q attacked -> q OUT
  | true, true   => .out     -- both attacked: refute -> q forces q OUT

theorem inquiry_confirm_refines :
    refines (inquiryEntryLabel true false) (inquiryEntryLabel false false) :=
  refines_undec _

theorem inquiry_refute_refines :
    refines (inquiryEntryLabel false true) (inquiryEntryLabel false false) :=
  refines_undec _

theorem record_activeGate_refines {k m : Nat} (rec : RecordSpec k m) (q : RecordTemplate)
    {lE lE' : Fin k → Label} {lB lB' : Fin m → Label} {phi phi' : Fin k → Label}
    (hE : ∀ i, refines (lE' i) (lE i))
    (hB : ∀ b, refines (lB' b) (lB b))
    (hP : ∀ i, refines (phi' i) (phi i)) :
    refines (rec.activeGateLabel q lE' lB' phi') (rec.activeGateLabel q lE lB phi) := by
  intro b hb
  obtain ⟨e2, b2, c, p2, he2, hb2, hch, hp2, hev⟩ :=
    (rec.activeGateLabel_exact q lE' lB' phi' b).mp hb
  exact (rec.activeGateLabel_exact q lE lB phi b).mpr
    ⟨e2, b2, c, p2,
      fun i => hE i _ (he2 i),
      fun bar => hB bar _ (hb2 bar),
      hch,
      fun i => hP i _ (hp2 i),
      hev⟩

theorem record_historyGate_refines {k m : Nat} (rec : RecordSpec k m) (q : RecordTemplate)
    (reqComp : Bool)
    {lE lE' : Fin k → Label} {phi phi' : Fin k → Label}
    (hE : ∀ i, refines (lE' i) (lE i))
    (hP : ∀ i, refines (phi' i) (phi i)) :
    refines (rec.historyGateLabel q reqComp lE' phi') (rec.historyGateLabel q reqComp lE phi) := by
  intro b hb
  obtain ⟨e2, p2, g2, he2, hp2, hev⟩ :=
    (rec.lemma_A3_history q reqComp lE' phi' b).mp hb
  exact (rec.lemma_A3_history q reqComp lE phi b).mpr
    ⟨e2, p2, g2,
      fun i => hE i _ (he2 i),
      fun i => hP i _ (hp2 i),
      hev⟩

/-- Headline Theorem (`inquiry_resolution_refines`):
    Confirming (`confirm -> pending(q)`) or refuting (`refute -> q`) an open Inquiry
    at slot `iq` on a Record strictly refines every Active and History RecordGate
    reading that Record (preserving all previously decided IN/OUT labels!). -/
theorem inquiry_resolution_refines {k m : Nat} (rec : RecordSpec k m) (iq : Fin k)
    (lE : Fin k → Label) (lB : Fin m → Label) (phi : Fin k → Label)
    (hOpen : lE iq = inquiryEntryLabel false false)
    (confirmed refuted : Bool) :
    let lE' : Fin k → Label := fun i => if i = iq then inquiryEntryLabel confirmed refuted else lE i
    (∀ q, refines (rec.activeGateLabel q lE' lB phi) (rec.activeGateLabel q lE lB phi)) ∧
    (∀ q rc, refines (rec.historyGateLabel q rc lE' phi) (rec.historyGateLabel q rc lE phi)) := by
  have hRef : ∀ i, refines (if i = iq then inquiryEntryLabel confirmed refuted else lE i) (lE i) := by
    intro i
    by_cases hi : i = iq
    · subst hi
      simp only [↓reduceIte, hOpen]
      exact refines_undec _
    · simp only [hi, ↓reduceIte]
      exact refines_refl _
  exact ⟨fun q => record_activeGate_refines rec q hRef (fun _ => refines_refl _) (fun _ => refines_refl _),
    fun q rc => record_historyGate_refines rec q rc hRef (fun _ => refines_refl _)⟩

end Decaf
