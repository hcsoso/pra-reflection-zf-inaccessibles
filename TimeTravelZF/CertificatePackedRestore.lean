import TimeTravelZF.CertificatePackedFacts
import TimeTravelZF.CertificatePackedSelect

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.PathFold
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel (pair fst snd)
open TreeScan.Travel.Inputs (Test.correct)
open TreeScan.Travel.Agreement.ProofTree
variable {n : Nat} {Δ : List (Formula n)} {H r d p a b x y z i : Term n}



open PRA.Specialize (closed termComp formulaComp)
open TreeScan.Travel.Inputs
namespace Packed
variable {c t : Term n}

namespace Vector
variable {m j : Nat}
set_option maxHeartbeats 1800000

open AnswerCode (head rest)
open AnswerCode.Route.Enumeration (extent position)
open AnswerCode.Route.Plan (catalogue sizeOfList)
open Admission.Verify.Ceiling (physicalAt)
open Script.Scan (nonzeroTerm scopeValue)
variable {k : Nat} {v : Fin 23 → Term n}

open AnswerCode.Route.Service (source rootWidth)
open AnswerCode.Route.Service.Site.Trip.Issued (Account)
variable {Ξ : List (Formula 2)} {w g input atom pos tuple arity : Term 2}
variable {bankArgs : Fin 8 → Term 2} {tailArgs : Fin 7 → Term 2}


def restore {u : Fin 23 → Term 2}
    (r : Proof Ξ (.eq (.var 0) (u 0))) (e : Proof Ξ (.eq (u 1) atom)) :
    Equal Ξ u (layout (.var 0) atom (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) (bank u) (tail u)) := by
  intro j
  refine Fin.cases r.symmEq (fun j => ?_) j
  refine Fin.cases e (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  refine Fin.cases (.refl _) (fun j => ?_) j
  exact Fin.elim0 j

end Vector
end Packed
end TimeTravelZF.Arithmetic.Certificate.PathFold
