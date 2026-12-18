import TimeTravelZF.BoundarySupplyAutomatic
import TimeTravelZF.BoundaryChoiceReserve
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Launch
variable {driver : Program 3}

namespace BankSeed
variable {X W I U V : Term n}

namespace Numerals
variable {M : Term n}

namespace Batch
variable {P Q : Term n}

namespace Supply
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open Source.Quote (num)
variable {pc xs : Term n} {idx depth nums : Nat} {term : Aux.Num} {Γ : Aux.Ctx}
variable {PC EnvCode Values fallback : Program 3}

namespace Physical
open ChoiceBatch (Link linked)
variable {log ctx cs key mark pivot tick₁ tick₂ credit hist₁ hist₂ : Term n}

open Travel.Agreement.ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (noteAt refAt)
variable {receiver : Term n}


namespace Opening

def pivotAt (k : Nat) (cfg : Header n) :=
  Series.handle k cfg.budget cfg.archive cfg.base cfg.height 2

def page (k : Nat) (cfg : Header n) :=
  Series.body k cfg.budget cfg.archive cfg.base cfg.height 3

def stampAt (k : Nat) (cfg : Header n) (i : Nat) :=
  time k cfg.budget cfg.archive cfg.base cfg.height i

def pointsToReserve (k : Nat) (cfg : Header n) (src : Row n) (receiver : Term n) :=
  Formula.conj (.eq (firstDot receiver) src.key)
    (.conj (.eq (secondDot receiver) src.marker) (.eq (original receiver) (pivotAt k cfg)))

def retarget (link : Link Δ k N p b x z u j l A B c C D)
    (keyEq : Proof Δ (.eq (firstDot receiver) x))
    (markerEq : Proof Δ (.eq (secondDot receiver) z))
    (pivotEq : Proof Δ (.eq (original receiver) j)) :
    Proof Δ (registered k N p b receiver u l A B c C D) := by
  have idx := mapOne Lists.indices pivotEq.symmEq
  have dotEq := mapTwo .pairCode (Proof.refl l) (mapTwo .pairCode (Proof.refl .one)
    (mapTwo .pairCode (Proof.refl A) (mapTwo .pairCode (Proof.refl N) idx)))
  have out : Link Δ k N p b (firstDot receiver) (secondDot receiver) u
      (original receiver) l A B c C D :=
    ⟨(mapTwo Lists.member (.refl _) (mapTwo .pairCode keyEq markerEq)).eqTrans link.marked,
      (mapTwo (Machine.ordinary k) (.refl _) keyEq).eqTrans link.key,
      (mapTwo (Machine.ordinary k) (.refl _) markerEq).eqTrans link.marker,link.past,
      (mapTwo (Machine.ordinary k) (.refl _) pivotEq).eqTrans (link.pivot.eqTrans (mapOne .succ dotEq)),
      (mapTwo Lists.lookup (.refl _) pivotEq).eqTrans (link.seen.eqTrans (mapOne .succ keyEq.symmEq)),
      replaceBound (.refl _) (mapOne .succ keyEq.symmEq) link.bound,
      (mapTwo Lists.member (.refl _) (mapTwo .pairCode keyEq keyEq)).eqTrans link.selfLink⟩
  exact out.give

def reserve (ok : Proof Δ (History.ready k cfg src)) :
    Link Δ k cfg.budget src.log src.board src.key src.marker (page k cfg)
      (pivotAt k cfg) cfg.height (stampAt k cfg 2) (stampAt k cfg 3)
      src.amount src.first src.second := by
  have v := Reserve.unpack (Proof.conjRight ok)
  exact ⟨v.mark,v.key,v.marker,v.past,Series.ordinaryAt (l := 2) (h := 3)
    k cfg.budget cfg.archive cfg.base cfg.height (by decide),v.seen,v.hj,v.selfLink⟩

def register (ok : Proof Δ (History.ready k cfg src))
    (address : Proof Δ (pointsToReserve k cfg src receiver)) :
    Proof Δ (registered k cfg.budget src.log src.board receiver (page k cfg) cfg.height
      (stampAt k cfg 2) (stampAt k cfg 3) src.amount src.first src.second) :=
  retarget (reserve ok) (.conjLeft address) (.conjLeft (.conjRight address))
    (.conjRight (.conjRight address))

def rankCode : Program 1 := Inputs.Test.term (source (.var 0))

def gradeFor (readTree : Program 1) : Program 1 :=
  gradeCode.apply₁ (rankCode.apply₁ readTree)

def gradeEq (readTree : Program 1) (g : Term n) :
    Proof Δ (.eq (.unary (gradeFor readTree) g) (.unary gradeCode (source (.unary readTree g)))) := by
  let ys : Fin 1 → Term n := Fin.cases g Fin.elim0
  have h := Inputs.Test.termEq (Δ := Δ) (Fin.cases (.unary readTree g) Fin.elim0) (source (.var 0))
  simp only [source,sourceF,refAt,Cert.pointer,Cert.details,hd,fst,snd,Term.subst_unary,Term.subst] at h
  exact unaryComp gradeCode _ ys ((unaryComp rankCode readTree ys (.refl _)).eqTrans h)

def initialGrade (k : Nat) (next : Program 3) (p : Term n) :
    let g := SourceBudget.input k p
    let src := now k (start k next) g .one
    Proof Δ (.eq src.grade src.amount) := by
  have eq := afterFirst (Δ := Δ) k next (SourceBudget.input k p)
  have amount := mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (mapOne .leftCode eq)))
  have grade := mapOne .leftCode (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode eq)))
  exact grade.eqTrans ((ChoiceBatch.untapped k next p).eqTrans amount.symmEq)

def gradeAfter {dst : Row n} (h₁ : Proof Δ (matchesRow dst src)) :
    Proof Δ (.eq dst.grade src.grade) := by
  have h₂ := Proof.conjRight (Proof.conjRight (Proof.conjRight h₁))
  have h₃ := Proof.conjRight (Proof.conjRight (Proof.conjRight h₂))
  exact .conjLeft (.conjRight (.conjRight (.conjRight h₃)))

def paid (readTree : Program 1)
    (out : Proof Δ (result k policy g i L w a b j z log))
    (credit : Proof Δ (Internal.lower (now k policy g i).amount
      (Funding.required (source (.unary readTree g)))))
    (eq : Proof Δ (.eq (now k policy g i).grade (now k policy g i).amount)) :
    let H := Term.unary (gradeFor readTree) g
    Proof Δ (.conj (Internal.lower (Funding.required (source (.unary readTree g))) (.unary .succ H))
      (Internal.lower (now k policy g (.unary .succ i)).grade H)) := by
  have hg := gradeEq (Δ := Δ) readTree g
  have step := gradeAfter (Proof.conjLeft (Proof.conjRight (Proof.conjRight out)))
  have room := replaceBound (.refl _) (mapOne .succ hg.symmEq) (withinSelf
    (Δ := Δ) (Funding.required (source (.unary readTree g))))
  have le := extendBound (extendBound credit room)
    (fitOfGap ((addSucc _ .zero).eqTrans (mapOne .succ (addZero _))))
  exact .conjIntro room (replaceBound (step.eqTrans eq).symmEq (.refl _) le)

end Opening

end Physical
end Supply
end Batch
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
