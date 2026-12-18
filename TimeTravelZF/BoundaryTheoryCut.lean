import TimeTravelZF.BoundaryUniverseProof
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Theory.Compile
open Aux Aux.Boundary ZF.Bisimulation

theorem assumptionFits (k : Nat) : (assumption k).Fits 0 0 :=
  F.embed_fits (templates.preservesScope
    ((ZF.Formula.scoped_ex _ _).mpr (ZF.Boundary.scoped_tower k))) 0

def boundaryRefutation (k : Nat) (d : ZF.Script) (ok : refutes (k+1) d = true) :
    Der 0 0 [hypothesis k] := by
  refine Der.cut (assumptionFits k) (Der.keep ?_ (fromRefutation k d ok)) (universeProof k)
  intro X hx
  rw [List.mem_singleton.mp hx]
  exact List.mem_cons_self ..

def boundaryProof (k : Nat) (d : ZF.Script) (A : ZF.Formula) (ok : proves (k+1) d A = true) :
    Der 0 0 [(interpreted A).neg,hypothesis k] := by
  refine Der.cut (assumptionFits k) (Der.keep ?_ (fromProof k d A ok))
    (Der.keep ?_ (universeProof k))
  · intro X hx
    rcases List.mem_cons.mp hx with rfl | last
    · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
    rw [List.mem_singleton.mp last]
    exact List.mem_cons_self ..
  · intro X hx
    rcases List.mem_cons.mp hx with rfl | last
    · exact List.mem_cons_self ..
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ last)

end TimeTravelZF.Inaccessible.Theory.Compile
