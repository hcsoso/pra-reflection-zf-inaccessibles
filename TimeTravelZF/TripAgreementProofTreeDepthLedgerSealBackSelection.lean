import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackIteration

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

namespace Seal.Back
open Support.Check (rep)
variable {tape arg out : Term n}


namespace Uniform

open Arithmetic.Stopping Candidates

/-- Only three free numbers are needed to specify the update, namely
the previous witness, its index and the proposed refutation. -/
structure Selection (driver : Program 4) (test : Program 2) where
  seed : Candidates (Candidates.hit (n := 1) test (pair (.var 0) .zero))
    [.eq (.unary refuteZF (.var 0)) .one]
  update : Candidates (Candidates.hit (n := 3) test (pair (.var 2) (.unary .succ (.var 1))))
    [Candidates.hit test (pair (.var 2) (.var 1)) (.var 0)]
  legal : ∀ {n : Nat} {Δ : List (Formula n)} {p i z : Term n},
    Proof Δ (Candidates.hit test (pair p i) z) → Proof Δ ((source driver).data.legalAt p (.unary .succ i))

namespace Selection
variable {test : Program 2} (S : Selection driver test)

theorem identitySubst (a : Term n) : a.subst Term.var = a := by
  induction a with
  | var => rfl
  | app f xs ih =>
    simp only [Term.subst]
    exact congrArg (Term.app f) (funext ih)

def compile (a : Term n) :
    Proof Δ (.eq (.app (Test.term a) Term.var) a) := by
  have e := Test.termEq (Δ := Δ) Term.var a
  rw [identitySubst] at e
  exact e

def first := Candidates.choose test (pair (.var 0) .zero) S.seed.terms
def nextTerm := Candidates.choose test (pair (.var 2) (.unary .succ (.var 1))) S.update.terms

def machine : Machine :=
  ⟨Test.term S.first,(Test.term S.nextTerm).apply₃ (.proj 1) (.proj 0) (.proj 2),test⟩

def firstEq {Γ : List (Formula 1)} :
    Proof Γ (.eq (.unary S.machine.start (.var 0)) S.first) := by
  refine Proof.eqTrans ?_ (compile S.first)
  refine Proof.replaceArgs (f := Test.term S.first) (.refl _) ?_
  intro i
  refine Fin.cases ?_ (fun j => Fin.elim0 j) i
  exact .refl _

def nextEq {Γ : List (Formula 3)} :
    Proof Γ (.eq (.ternary S.machine.advance (.var 1) (.var 0) (.var 2)) S.nextTerm) := by
  let ts : Fin 3 → Term 3 := Fin.cases (.var 1) (Fin.cases (.var 0) (Fin.cases (.var 2) Fin.elim0))
  refine Proof.eqTrans ?_ (compile S.nextTerm)
  let ps : Arguments 3 3 := .cons (.proj 1) (.cons (.proj 0) (.cons (.proj 2) .nil))
  refine Proof.replaceArgs (f := Test.term S.nextTerm) (xs := argumentTerms ts ps)
    (.equation (.comp _ ps ts)) ?_
  intro i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j))) i
  · exact .equation (.proj 1 ts)
  · exact .equation (.proj 0 ts)
  · exact .equation (.proj 2 ts)

def law (M : Machine) (p i z : Term n) :=
  Formula.imp (M.checked p i z) (M.checked p (.unary .succ i) (.ternary M.advance i z p))

noncomputable def updateAt (z : Term 2) :
    Proof [] (law S.machine (.var 1) (.var 0) z) := by
  have h : Proof [] (law S.machine (.var 2) (.var 1) (.var 0) : Formula 3) :=
    .impIntro ((mapTwo test S.nextEq (.refl _)).eqTrans (Candidates.select S.update))
  have u := Proof.allElim (Δ := []) z (.allIntro h)
  simp only [law,Machine.checked,Candidates.hit,pair,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_one,Term.subst_unary,Term.subst_ternary,Term.subst,Fin.cases_zero] at u
  exact u

noncomputable def progress : (S.machine.data driver).Progress where
  start := by
    refine .impIntro (.conjIntro ?_ ((source driver).startLegal _))
    exact (S.machine.expose _ _).eqTrans ((mapTwo test ((recBase _ _ _).eqTrans S.firstEq) (.refl _)).eqTrans
      (Candidates.select S.seed))
  step := by
    let M := S.machine
    let p : Term 2 := .var 1
    let i : Term 2 := .var 0
    let A := (M.data driver).frame p i
    let B := (M.data driver).passes p
    have prev : Proof [B,A] (M.checked p i (M.state p i)) :=
      (M.expose p i).symmEq.eqTrans (.conjLeft
        (.impElim (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))
    have advance := Proof.impElim (PRA.under B (PRA.under A (S.updateAt (M.state p i)))) prev
    exact .impIntro (.impIntro (.conjIntro ((M.expose p _).eqTrans
      ((mapTwo test (recStep i p M.start M.advance) (.refl _)).eqTrans advance)) (S.legal prev)))

noncomputable def consistency : WithStop (onHistories boardMoves.legal) conZF :=
  boardMoves.consistency S.progress

end Selection

end Uniform
end Seal.Back
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
