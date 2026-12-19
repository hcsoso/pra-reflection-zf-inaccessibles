import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumGate

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Ledger
variable {labels next flag mark : Term n}

namespace Minimum.Gate

def bodies : Tree → List F
  | .least A _ => [A]
  | .cut _ u v => bodies u ++ bodies v
  | .keep _ u | .unpack _ _ u | .witness _ u | .witnessN _ u => bodies u
  | _ => []

theorem included {s z : Library.Site} (h : Reach s path z) :
    bodies z.tree ⊆ bodies s.tree := by
  induction h with
  | here => exact List.Subset.refl _
  | left _ ih => exact fun _ e => List.mem_append_left _ (ih e)
  | right _ ih => exact fun _ e => List.mem_append_right _ (ih e)
  | _ _ ih => exact ih

def catalog := Rows.failure (.var 0) ::
  (List.range 13).flatMap fun j => bodies (startAt j).tree

theorem contains {j : Nat} {A : F} {t : Num} (lt : j < 13)
    (h : Reach (startAt j) path ⟨.least A t,o,m,Γ⟩) : A ∈ catalog :=
  List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j,List.mem_range.mpr lt,included h (by simp [bodies])⟩)

def chain (fallback : Program 1) : List F → Program 1
  | [] => fallback
  | A :: L => ifOne (code A) (constNat 1 1) (chain fallback L)

def pass {A : F} {L : List F} (member : A ∈ L) (fallback : Program 1)
    (h : Proof Δ (.eq (.unary (code A) x) .one)) :
    Proof Δ (.eq (.unary (chain fallback L) x) .one) := by
  match L with
  | [] => contradiction
  | B :: L =>
    by_cases eq : A = B
    · subst B
      exact Orient.selectYes h (oneEq _)
    · exact Orient.split (.eq (.unary (code B) x) .one)
        (Orient.selectYes assumeEq (oneEq _))
        (Orient.selectNo (branchAssumption _) (PRA.under _ (pass ((List.mem_cons.mp member).resolve_left eq) fallback h)))

def fallbackPass (L : List F) (h : Proof Δ (.eq (.unary gate x) .one)) :
    Proof Δ (.eq (.unary (chain gate L) x) .one) := by
  match L with
  | [] => exact h
  | B :: L =>
    exact Orient.split (.eq (.unary (code B) x) .one)
      (Orient.selectYes assumeEq (oneEq _))
      (Orient.selectNo (branchAssumption _) (PRA.under _ (fallbackPass L h)))

def inspect {Δ : List (Formula n)} (L : List F)
    (success : Proof Δ (.eq (.unary (chain gate L) x) .one))
    (each : ∀ A ∈ L, Proof Δ (.imp (.eq (.unary (code A) x) .one) R))
    (other : Proof Δ (.imp (.eq (.unary gate x) .one) R)) : Proof Δ R := by
  match L with
  | [] => exact .impElim other success
  | A :: L =>
    let hit := Formula.eq (.unary (code A) x) .one
    refine Orient.split hit (.impElim (PRA.under _ (each A List.mem_cons_self)) assumeEq) ?_
    have no := branchAssumption (Δ := Δ) hit.neg
    have next : Proof (hit.neg :: Δ) (.eq (.unary (chain gate (A :: L)) x)
        (.unary (chain gate L) x)) := Orient.selectNo no (.refl _)
    exact inspect L (next.symmEq.eqTrans (PRA.under _ success))
      (fun B mem => PRA.under _ (each B (List.mem_cons_of_mem _ mem))) (PRA.under _ other)

def acceptsAll (fallback : Program 1) (A : F) (member : A ∈ catalog) :
    Build.Accepts (chain fallback catalog) A := by
  intro m Γ N b d w j log ann refs
  exact pass member fallback (accepts A N b d w j log ann refs)

end Minimum.Gate

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
