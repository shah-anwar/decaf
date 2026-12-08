import Decaf.CliqueEquivalence
import Decaf.Examples
import Decaf.InquiryRefinement
import Decaf.Records
import Decaf.SupersedeDung
import Decaf.V070Examples

-- Core Conditioning, Exactness & Clique Equivalence Theorems (preserved)
#print axioms Decaf.theorem2_sound
#print axioms Decaf.theorem2_exact
#print axioms Decaf.read_once_exact
#print axioms Decaf.forkSet_is_conditioning_set
#print axioms Decaf.fork_set_exact
#print axioms Decaf.minConditioningSet_is_conditioning_set
#print axioms Decaf.minConditioningSet_subset
#print axioms Decaf.theorem3_clique_preferred_equivalence
#print axioms Decaf.display_exact_selection
#print axioms Decaf.theorem3_conditioned_all_arguments
#print axioms Decaf.theorem3_minConditioningSet_all_arguments
#print axioms Decaf.admissibleWorld_realizable
#print axioms Decaf.conditioning_monotone

-- DeCAF v0.7.0 New Layer 1 Headline Theorems
#print axioms Decaf.RecordSpec.lemma_A3_supersede_active
#print axioms Decaf.RecordSpec.activeGateLabel_exact
#print axioms Decaf.RecordSpec.supersede_dormant_revive
#print axioms Decaf.RecordSpec.supersede_bar_attack_merges
#print axioms Decaf.RecordSpec.lemma_A3_history
#print axioms Decaf.RecordSpec.missing_ignored_when_tolerant
#print axioms Decaf.SupersedeDung.supersede_dung_preferred_iff_active_choice
#print axioms Decaf.SupersedeDung.theorem3_supersede_sceptical_preferred
#print axioms Decaf.inquiry_resolution_refines
