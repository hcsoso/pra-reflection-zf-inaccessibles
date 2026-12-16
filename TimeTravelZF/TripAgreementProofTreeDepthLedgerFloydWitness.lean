import TimeTravelZF.TripAgreementProofTreeDepthLedgerFloydSymmetry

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

namespace Floyd

namespace Search
variable {op : Program 2}

def choose (op : Program 2) : Program 3 :=
  ifOne (op.apply₂ (.proj 0) (.proj 2)) (.proj 0) (.proj 1)

def pick (op : Program 2) (g p : Term n) := Term.binary (Lists.fold (.zero 1) (choose op)) g p

def law (op : Program 2) : Law where
  claim g p _ := .imp (Grid.passes (Lists.existsIn op) g p)
    (.conj (mem g (pick op g p)) (Grid.passes op (pick op g p) p))
  free _ _ _ := .imp (.eq _ _) (.conj (.eq _ _) (.eq _ _))
  subst := by intros; simp only [mem,Grid.passes,pick,Formula.subst,Term.subst_binary,Term.subst_one]

def move (e : Proof Δ (.eq x y)) (hit : Proof Δ (mem g y)) (ok : Proof Δ (Grid.passes op y p)) :
    Proof Δ (.conj (mem g x) (Grid.passes op x p)) :=
  .conjIntro ((mapTwo Lists.member (.refl _) e).eqTrans hit) ((mapTwo op e (.refl _)).eqTrans ok)

def rules (op : Program 2) : (law op).Rules where
  nil := by
    intro m Γ p _
    have e := (foldNil (Δ := Γ) (.zero 1) (Grid.anyStep op) p).eqTrans (.equation (.zero _))
    exact .impIntro (.absurd (.impElim (.succNotZero .zero)
      ((assumeEq : Proof (Grid.passes (Lists.existsIn op) .zero p :: Γ)
        (Grid.passes (Lists.existsIn op) .zero p)).symmEq.eqTrans (PRA.under _ e))))
  cons := by
    intro m Γ x g p a ih
    let q := op.apply₂ (Program.proj (n := 3) 0) (.proj 2)
    let ys := input x (pick op g p) p
    let vs := input x (.binary (Lists.existsIn op) g p) p
    have test (z : Term m) : Proof Γ (.eq (.app q (input x z p)) (.binary op x p)) :=
      binaryComp op _ _ _ (.equation (.proj 0 _)) (.equation (.proj 2 _))
    have step := foldCons (Δ := Γ) (.zero 1) (choose op) x g p
    let P := Grid.passes op x p
    refine Orient.split P ?_ ?_
    · have yes := branchAssumption (Δ := Γ) P
      have e := (PRA.under P step).eqTrans (Orient.selectYes
        ((PRA.under P (test _)).eqTrans yes) (.equation (.proj 0 ys)))
      exact .impIntro (PRA.under _ (move e (memHead x g) yes))
    · have no (z : Term m) : Proof (P.neg :: Γ) (Formula.eq (.app q (input x z p)) .one).neg :=
        .impIntro (.impElim (PRA.under _ (branchAssumption P.neg))
          ((PRA.under _ (PRA.under _ (test z).symmEq)).eqTrans assumeEq))
      have e := (PRA.under P.neg step).eqTrans (Orient.selectNo (no _) (.equation (.proj 1 ys)))
      have tail := (foldCons (Δ := P.neg :: Γ) (.zero 1) (Grid.anyStep op) x g p).eqTrans
        (Orient.selectNo (no _) (.equation (.proj 1 vs)))
      let Q := Grid.passes (Lists.existsIn op) (push x g) p
      have rest := Proof.impElim (PRA.under Q (PRA.under P.neg ih))
        ((PRA.under Q tail.symmEq).eqTrans assumeEq)
      exact .impIntro (move (PRA.under Q e) (memTail x (.conjLeft rest)) (.conjRight rest))

def extract (h : Proof Δ (Grid.passes (Lists.existsIn op) g p)) :
    Proof Δ (.conj (mem g (pick op g p)) (Grid.passes op (pick op g p) p)) :=
  .impElim ((law op).prove (rules op) g p .zero) h
end Search

end Floyd

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
