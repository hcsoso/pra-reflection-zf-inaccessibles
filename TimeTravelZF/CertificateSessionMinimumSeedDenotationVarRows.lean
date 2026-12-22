import TimeTravelZF.CertificateSessionMinimumSeedDenotationRows
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SeedDenotation
open Program PRLogic PRA Scan Scan.MP
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement hiding project
open Assembly
open Indexed (X W fetch scan)
open Translation (split leftAt rightAt fromLeft fromRight fromTail fromDeeper)
open DenialCode (termP atomP formP)
variable {n : Nat} {Δ : List (Formula n)}
variable {w v z x y a b d m i : Term n}
set_option maxHeartbeats 1000000

open TreeScan.Library
open TreeScan.Library.Partial (protectSlot zeroSlot)
open TreeScan.Travel (fst snd)
open Inaccessible.Induction.Transfer
open Script.Scan TreeScan Lowering
open TreeScan.Travel.Inputs.Archive.Links.Cert.Vault.Special.Mixed (selectLive selectZero)
namespace TermLink
variable {u t p q r : Term n}

open Inaccessible.Induction
open Template (Row pairMove)
open ClaimCode.Path (fromEnv)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open SourceProgram.Checked (quotedTerm normalized)
open SourceProgram.Checked.AllowanceRead (target)
variable {g : Term n}

def freeLaw (d u v x j y q : Term n) : Proof Δ
    (.imp (.eq (.binary .add d j) x) (.imp (.eq (Env.get v j) y)
      (.imp (.eq q (tagTerm 0 x)) (link d u v (Inaccessible.Induction.Transfer.Literal.numeral y) q)))) := by
  refine .impIntro (.impIntro (.impIntro ?_))
  have h := PRA.under (.eq q (tagTerm 0 x)) (PRA.under (.eq (Env.get v j) y)
    (assumeEq (Δ := Δ) (a := .binary .add d j) (b := x)))
  have e := (mapTwo .sub h.symmEq (.refl d)).eqTrans (cancelFirst d j)
  exact (free u (withinOf h) ((mapTwo getDefault (.refl v) e).eqTrans (.logical (.premise (.succ .zero))))).eqTrans
    (mapTwo Partial.closeCode assumeEq.symmEq (.refl _))

def boundLaw (d u v x q : Term n) : Proof Δ
    (.imp (lower d (.unary .succ x)) (.imp (.eq q (tagTerm 0 x)) (link d u v q q))) := by
  refine .impIntro (.impIntro ?_)
  exact (mapTwo Partial.closeCode assumeEq (.refl _)).eqTrans
    ((bound (d := d) (x := x) u v (.logical (.premise (.succ .zero)))).eqTrans
      (mapTwo Partial.closeCode assumeEq.symmEq (.refl _)))

def shiftAt (h : Proof Δ (.eq a b)) :
    Proof Δ (.eq (Walk.raised 1 a) (Walk.Action.term .shift .zero b)) :=
  (Walk.raisedNext 0 a).eqTrans (Template.Root.congr .shift .zero ((Walk.raisedZero _).eqTrans h))

def boundShift (lt : Proof Δ (.eq (.binary .sub d x) (.unary .succ a))) :
    Proof Δ (.eq (Walk.raised 1 (arithmetic (cons .zero x) d)) (quotedTerm (cons .zero x))) := by
  have e := SourceProgram.Checked.tagOk (Δ := Δ) 0 (SourceProgram.Checked.literalOk x)
  exact (shiftAt (localEq x d lt)).eqTrans (((SourceProgram.Checked.runGround e).fixed .shift .zero).eqTrans
    (SourceProgram.Checked.runMove (SourceProgram.Checked.varEq x .zero)).symmEq)

def freeShift (ge : Proof Δ (.eq (.binary .sub d x) .zero)) :
    Proof Δ (.eq (Walk.raised 1 (arithmetic (cons .zero x) d))
      (ClaimCode.Path.unary Inaccessible.Induction.Transfer.Literal.program
        (cons .zero (.unary .succ (.unary .succ (.binary .sub x d)))))) :=
  (shiftAt (freeEq x d ge)).eqTrans
    (ClaimCode.Path.unaryAction _ .shift (Template.Root.shift (withinOf (zeroAdd _))))

def rightMove (d : Term n) (e : Proof Δ (.eq x y)) :
    Proof Δ (.eq (SourceProgram.Checked.NumeralOrder.bound d x)
      (SourceProgram.Checked.NumeralOrder.bound d y)) :=
  pairMove 1 (binMove (program .add) e (binMove (program .sub) (.refl _) e)) (.refl _)

def qOk (w x : Term n) : Proof Δ (expression w (quotedTerm (cons .zero x))) :=
  moveExpr (SourceProgram.Checked.runMove (SourceProgram.Checked.varEq x .zero))
    (SourceProgram.Checked.runOk w (SourceProgram.Checked.tagOk 0 (SourceProgram.Checked.literalOk x)))

def boundRow (s : Scope Δ w g m u v) (lt : Proof Δ (.eq (.binary .sub d x) (.unary .succ a))) :
    Row Δ w g (goal d u v (cons .zero x)) := by
  let q := quotedTerm (cons .zero x)
  have h := bigger (liveEq lt.symmEq (.succNotZero _))
  have p := (SourceProgram.Checked.NumeralOrder.liftBound s.ctx h).cast
    (rightMove _ (AnswerCode.Route.Service.numeralStep x))
  have t := SourceProgram.Checked.Literal.variableRow (fromEnv s.ctx) x
  have hd := numeralOk (Δ := Δ) w d
  have hq := qOk (Δ := Δ) w x
  have ok : ∀ i, Proof Δ (expression w (args (target d) u v (target x) q i)) :=
    Fin.cases hd (Fin.cases s.hu (Fin.cases s.hv (Fin.cases (numeralOk w x) (Fin.cases hq (fun k => Fin.elim0 k)))))
  let L := boundLaw (n := 5) (Δ := []) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
  have r := Template.Standard.applyFixed (directValid ok) (fromEnv s.ctx) L
  have out := linkedOk hd s.hu s.hv hq hq
  have mid := arrowOk (Pattern.formProof (directValid ok).valid (.eq (.var 4) (tagTerm 0 (.var 3)))) out
  refine Template.Row.cast ?_ (move (target d) u v (boundShift lt).symmEq (.refl q))
  exact ⟨_,applyRow s.ctx out (applyRow s.ctx mid r.check p.check) t.check⟩

end TermLink

end TimeTravelZF.Arithmetic.Certificate.SeedDenotation
