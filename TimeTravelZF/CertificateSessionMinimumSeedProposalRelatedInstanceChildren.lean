import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstanceLeaf

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA
variable {n : Nat} {Δ : List (Formula n)}
namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}
namespace ProofTree.Path.Retain.Related.NumberFormula
open Inputs Inputs.Archive Inputs.Archive.Links ObjectWalk
open Arithmetic.Certificate
open Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Assembly
open Cert (header pointer)
open Cert.Vault.Correspondence (agreement)
set_option maxRecDepth 6500
set_option maxHeartbeats 650000
namespace ShiftLink

open Pass (smallerBody smallerLeft smallerRight)

def reindex (e : Proof Δ (.eq k d)) (old : Proof Δ (SlotMap.reads liftIndex g d .zero x y)) :
    Proof Δ (SlotMap.reads liftIndex g k .zero x y) :=
  (mapTwo (Inputs.check (SlotMap.test liftIndex)) (.refl _)
    (mapTwo .pairCode (mapTwo .pairCode e (.refl _)) (.refl _))).eqTrans old

variable (F : Frame Δ t v f y g)
include F

def Frame.both (h : Term n) (e : Proof Δ (.eq (hd f) (.numeral 9))) :
    Proof Δ (.conj (Related.link code t h v (lhs f) y (lhs g))
      (Related.link code t h v (rhs f) y (rhs g))) := by
  let tag := F.tag.eqTrans e
  have reg := NumberLift.rewrite (pairEq (j := 8) tag).symmEq F.reg
  have split := NumberLift.parts ((Opening.both _ _).symmEq.eqTrans reg)
  have out := NumberFormula.both (depth y t) tag
  have eq := mapOne .rightCode (mapOne .pred F.target)
  exact .conjIntro (give _ (.conjIntro split.conjLeft
    (.conjIntro (out.conjLeft.symmEq.eqTrans (mapOne .leftCode eq))
      (.conjIntro F.objects (.conjIntro F.room (restrictSlots F.rd (withinPrev (smallerLeft tag))))))))
    (give _ (.conjIntro split.conjRight
      (.conjIntro (out.conjRight.symmEq.eqTrans (mapOne .rightCode eq))
        (.conjIntro F.objects (.conjIntro F.room (restrictSlots F.rd (withinPrev (smallerRight tag))))))))

def Frame.object (h a : Term n) (e : Proof Δ (.eq (hd f) (.numeral 10))) :
    Proof Δ (Related.link code t (.unary .pred h) (Env.extended false v a) (tl f)
      (Env.extended false y a) (tl g)) := by
  let tag := F.tag.eqTrans e
  have reg := NumberLift.rewrite (unpack (j := 9) tag).symmEq F.reg
  have body := NumberLift.body ((Opening.unary 10 (Consistency.form10 _)).symmEq.eqTrans reg)
  have ey := Env.extendEq (Δ := Δ) false y a
  have ev := Env.extendEq (Δ := Δ) false v a
  have eq := mapOne Lists.size ey.conjRight
  have k : Proof Δ (.eq (depth (Env.extended false y a) t) (depth y t)) := mapTwo .sub eq (.refl _)
  have target := (NumberFormula.object (depth y t) tag).symmEq.eqTrans
    (mapOne .rightCode (mapOne .pred F.target))
  have obj := ey.conjLeft.eqTrans ((mapTwo .nodeCode (.refl _) F.objects).eqTrans ev.conjLeft.symmEq)
  have rd := SlotMap.change ey.conjRight.symmEq ev.conjRight.symmEq
    (restrictSlots F.rd (withinPrev (smallerBody (m := 9) tag)))
  exact give _ (.conjIntro body (.conjIntro ((mapTwo _ (.refl _) k).eqTrans target)
    (.conjIntro obj (.conjIntro (replaceBound eq.symmEq (.refl _) F.room) (reindex k rd)))))

def Frame.number (h a : Term n) (e : Proof Δ (.eq (hd f) (.numeral 11))) :
    Proof Δ (Related.link code t h (Env.extended true v a) (tl f)
      (Env.extended true y a) (tl g)) := by
  let tag := F.tag.eqTrans e
  have reg := NumberLift.rewrite (unpack (j := 10) tag).symmEq F.reg
  have body := NumberLift.body ((Opening.unary 11 (Consistency.form11 _)).symmEq.eqTrans reg)
  have ey := Env.extendEq (Δ := Δ) true y a
  have ev := Env.extendEq (Δ := Δ) true v a
  have eq := (mapOne Lists.size ey.conjRight).eqTrans (sizeCons _ _)
  have room : Proof Δ (.eq (.binary .add t (.unary .succ (depth y t))) (size (Env.nums (Env.extended true y a)))) :=
    (addSucc _ _).eqTrans ((mapOne .succ F.room).eqTrans eq.symmEq)
  have k : Proof Δ (.eq (depth (Env.extended true y a) t) (.unary .succ (depth y t))) :=
    (mapTwo .sub room.symmEq (.refl _)).eqTrans (cancelFirst _ _)
  have target := (NumberFormula.number (depth y t) tag).symmEq.eqTrans
    (mapOne .rightCode (mapOne .pred F.target))
  have obj := ey.conjLeft.eqTrans (F.objects.eqTrans ev.conjLeft.symmEq)
  have rd := nextSlots a F.rd (withinPrev (smallerBody (m := 10) tag))
  exact give _ (.conjIntro body (.conjIntro ((mapTwo _ (.refl _) k).eqTrans target)
    (.conjIntro obj (.conjIntro (fitOfGap room) (reindex k rd)))))

end ShiftLink
end ProofTree.Path.Retain.Related.NumberFormula
end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
