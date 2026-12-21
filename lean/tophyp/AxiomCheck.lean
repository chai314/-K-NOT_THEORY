/-
  AxiomCheck — the axioms of the main theorems.  `#guard_msgs` makes the build of this file fail if a
  list differs from Lean's standard three axioms (for example if `sorryAx` or `Lean.ofReduceBool` appears).
-/
import Len52
import TopHyp52

/-- info: 'Len52.no_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Len52.no_short

/-- info: 'TopHyp52.topHyp6_P36' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopHyp52.topHyp6_P36

/-- info: 'TopHyp52.no_short_P36' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms TopHyp52.no_short_P36

#print axioms Len52.Search.search_complete
#print axioms Len52.exists_survivor
#print axioms Len52.compCert_of_checks
#print axioms Len52.colorCheck_sound
#print axioms Len52.square_ok
#print axioms Len52.w52_facts
#print axioms Len52.PD.w52_pd

#print axioms TopHyp52.feasible_iff
#print axioms TopHyp52.simple_iff
#print axioms TopHyp52.deltaMove_iff
#print axioms TopHyp52.Equiv.map
#print axioms TopHyp52.latPoly_simple
#print axioms TopHyp52.simple_wpoly
#print axioms TopHyp52.flip_equiv
#print axioms TopHyp52.uturn_equiv
#print axioms TopHyp52.knotClass
#print axioms TopHyp52.knotType_of_equiv
#print axioms TopHyp52.knotType_of_equiv_mirror
