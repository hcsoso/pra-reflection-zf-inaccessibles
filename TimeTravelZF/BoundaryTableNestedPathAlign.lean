import TimeTravelZF.BoundaryTableNestedPathFrame

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Path
open PairRange

namespace Retain

namespace PhysicalReturn
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested renaming test → physicalTest
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Restore (relation)
open ObjectWalk
open Depth.Ledger.Floyd (boardClosed)
variable {k : Nat} {key H out : Term n}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Restore

open Context (equalEnv)

def viaBoard (h : Proof Δ (matchAt s y v g f)) : Proof Δ (eitherAt s y v g f) :=
  .impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ h)))

def viaEnv (e : Proof Δ (.eq g f)) (h : Proof Δ (equalEnv v y)) :
    Proof Δ (eitherAt s y v g f) :=
  .impIntro (PRA.under _ (.conjIntro e h))

def byAlignment {R : Formula n} (dir : Proof Δ (eitherAt s y v g f))
    (physical : ∀ {Γ : List (Formula n)}, Proof Γ (boardClosed s) → Proof Γ (relation s y v g f) → Proof Γ R)
    (same : ∀ {Γ : List (Formula n)}, Proof Γ (.eq g f) → Proof Γ (equalEnv v y) → Proof Γ R) :
    Proof Δ R := by
  refine casesOf (P := matchAt s y v g f) (Q := sameAt y v g f) dir ?_ ?_
  · exact physical (.conjLeft (.logical (.premise .zero))) (.conjRight (.logical (.premise .zero)))
  · exact same (.conjLeft (.logical (.premise .zero))) (.conjRight (.logical (.premise .zero)))

def eitherTag (dir : Proof Δ (eitherAt s y v g f)) : Proof Δ (.eq (hd g) (hd f)) :=
  byAlignment dir (fun _ rel => tagEq rel) (fun e _ => mapOne .leftCode (mapOne .pred e))

def eitherRecode (ef : Proof Δ (.eq f a)) (eg : Proof Δ (.eq g b))
    (dir : Proof Δ (eitherAt s y v g f)) : Proof Δ (eitherAt s y v b a) := by
  refine casesOf (P := matchAt s y v g f) (Q := sameAt y v g f) dir ?_ ?_
  · have h : Proof (matchAt s y v g f :: Δ) (matchAt s y v g f) := .logical (.premise .zero)
    exact viaBoard (.conjIntro (.conjLeft h) (recode (PRA.under _ ef) (PRA.under _ eg) (.conjRight h)))
  · have h : Proof (sameAt y v g f :: Δ) (sameAt y v g f) := .logical (.premise .zero)
    exact viaEnv ((PRA.under _ eg.symmEq).eqTrans ((Proof.conjLeft h).eqTrans (PRA.under _ ef))) (.conjRight h)

def stripTag {j : Nat} (e : Proof Δ (.eq (tagTerm j g) (tagTerm j f))) : Proof Δ (.eq g f) :=
  (tailEq _ _).symmEq.eqTrans ((mapOne .rightCode (mapOne .pred e)).eqTrans (tailEq _ _))

def eitherPair (dir : Proof Δ (eitherAt s y v (joinCode 9 f g) (joinCode 9 a b))) :
    Proof Δ (.conj (eitherAt s y v f a) (eitherAt s y v g b)) := by
  refine byAlignment dir ?_ ?_
  · intro Γ closed rel
    have p := pairRelation rel
    exact .conjIntro (viaBoard (.conjIntro closed (.conjLeft p))) (viaBoard (.conjIntro closed (.conjRight p)))
  · intro Γ e eq
    have p := stripTag e
    exact .conjIntro (viaEnv ((pairFields.left _ _).symmEq.eqTrans
      ((mapOne .leftCode p).eqTrans (pairFields.left _ _))) eq)
      (viaEnv ((pairFields.right _ _).symmEq.eqTrans ((mapOne .rightCode p).eqTrans (pairFields.right _ _))) eq)

def extendSame (num : Bool) (x : Term n) (eq : Proof Δ (equalEnv v y)) :
    Proof Δ (equalEnv (Env.extended num v x) (Env.extended num y x)) := by
  have V := Env.extendEq (Δ := Δ) num v x
  have Y := Env.extendEq (Δ := Δ) num y x
  refine .conjIntro ((Proof.conjLeft V).eqTrans (Proof.eqTrans ?_ (Proof.conjLeft Y).symmEq))
    ((Proof.conjRight V).eqTrans (Proof.eqTrans ?_ (Proof.conjRight Y).symmEq))
  · cases num
    · exact mapTwo .nodeCode (.refl _) (.conjLeft eq)
    · exact .conjLeft eq
  · cases num
    · exact .conjRight eq
    · exact mapTwo .nodeCode (.refl _) (.conjRight eq)

def eitherObject (dir : Proof Δ (eitherAt s y v (tagTerm 10 g) (tagTerm 10 f)))
    (self : Proof Δ (Travel.Agreement.agrees s x x)) :
    Proof Δ (eitherAt s (Env.extended false y x) (Env.extended false v x) g f) := by
  let P := matchAt s y v (tagTerm 10 g) (tagTerm 10 f)
  let Q := sameAt y v (tagTerm 10 g) (tagTerm 10 f)
  refine casesOf (P := P) (Q := Q) dir ?_ ?_
  · have h : Proof (P :: Δ) P := .logical (.premise .zero)
    exact viaBoard (.conjIntro (.conjLeft h) (objectRelation (.conjRight h) (PRA.under _ self)))
  · have h : Proof (Q :: Δ) Q := .logical (.premise .zero)
    exact viaEnv (stripTag (.conjLeft h)) (extendSame false _ (.conjRight h))

def eitherNumber (x : Term n) (dir : Proof Δ (eitherAt s y v (tagTerm 11 g) (tagTerm 11 f))) :
    Proof Δ (eitherAt s (Env.extended true y x) (Env.extended true v x) g f) :=
  byAlignment dir (fun closed rel => viaBoard (.conjIntro closed (numberRelation x rel)))
    (fun e eq => viaEnv (stripTag e) (extendSame true _ eq))

end PhysicalReturn
end Retain
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
