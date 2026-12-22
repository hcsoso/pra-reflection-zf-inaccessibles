import TimeTravelZF.CertificateSessionMinimumSeedDenotationShift
import TimeTravelZF.CertificateClosureRows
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

open ClaimCode.Operand (quoteOk)
open Bounds (inTerm)
open Descent (room)
def size (m : Term n) := Term.unary .succ (.unary .succ m)

def constAt (d u x : Term n) :
    Proof Δ (.eq (close d u (tagTerm 1 x)) (tagTerm 0 .zero)) :=
  (Partial.highEq protectSlot zeroSlot _ _).eqTrans
    (fixedEq 0 (.equation (.zero (slots x (TreeScan.Travel.pair d u)))))

def zeroLaw (d u v x q : Term n) : Proof Δ
    (.imp (.eq q (tagTerm 1 x)) (link d u v (tagTerm 1 x) q)) := by
  refine .impIntro ?_
  exact (constAt d u x).eqTrans ((constAt d v x).symmEq.eqTrans
    (mapTwo Partial.closeCode assumeEq.symmEq (.refl _)))

def zeroRow (s : Scope Δ (size m) g m u v)
    (ok : Proof Δ (inTerm (room m d) (cons .one .zero))) :
    Row Δ (size m) g (goal d u v (cons .one .zero)) := by
  let q := quotedTerm (n := n) (cons .one .zero)
  have hd := numeralOk (Δ := Δ) (size m) d
  have hq := quoteOk (size m) ok
  have hs := Assembly.literalOk (Δ := Δ) (size m)
  have valid : ∀ i, Proof Δ (expression (size m) (args (target d) u v zeroCode q i)) :=
    Fin.cases hd (Fin.cases s.hu (Fin.cases s.hv (Fin.cases hs (Fin.cases hq (fun k => Fin.elim0 k)))))
  let L := zeroLaw (n := 5) (Δ := []) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)
  have f := Template.Standard.applyFixed (directValid valid) (fromEnv s.ctx) L
  have out := linkedOk hd s.hu s.hv (standardOk 1 hs) hq
  have r := SourceProgram.Checked.zeroRow (fromEnv s.ctx) .zero
  have e := (raiseMove (zeroEq (Δ := Δ) d)).eqTrans ((raiseTag 1 _).eqTrans
    (standardMove 1 ((shifted _).symmEq.eqTrans (Template.Root.fixedZero .shift .zero))))
  refine Template.Row.cast ?_ (move (target d) u v e.symmEq (.refl q))
  exact ⟨_,applyRow s.ctx out f.check r.check⟩

def succLaw (d u v a b q : Term n) : Proof Δ
    (.imp (.eq q (tagTerm 2 b)) (.imp (link d u v a b) (link d u v (tagTerm 2 a) q))) := by
  refine .impIntro (.impIntro ?_)
  exact (succ (d := d) (u := u) (v := v) (a := a) (b := b) assumeEq).eqTrans
    (mapTwo Partial.closeCode (PRA.under _ assumeEq).symmEq (.refl _))

def succRow (s : Scope Δ (size m) g m u v)
    (ok : Proof Δ (inTerm (room m d) (cons (.numeral 2) a)))
    (l : Row Δ (size m) g (goal d u v a)) :
    Row Δ (size m) g (goal d u v (cons (.numeral 2) a)) := by
  let q := quotedTerm (cons (.numeral 2) a)
  let xs : Fin 6 → Term n := Fin.cases q (args (target d) u v (Walk.raised 1 (arithmetic a d)) (quotedTerm a))
  have hd := numeralOk (Δ := Δ) (size m) d
  have hq := quoteOk (size m) ok
  have c := Bounds.transport (Bounds.nextEq a) ok
  have ha := raiseOk (termProof m d c)
  have hb := quoteOk (size m) c
  have valid : ∀ i, Proof Δ (expression (size m) (xs i)) :=
    Fin.cases hq (Fin.cases hd (Fin.cases s.hu (Fin.cases s.hv (Fin.cases ha (Fin.cases hb (fun k => Fin.elim0 k))))))
  let L := succLaw (n := 6) (Δ := []) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 0)
  have f := Template.Standard.applyFixed (directValid valid) (fromEnv s.ctx) L
  have out := linkedOk hd s.hu s.hv (standardOk 2 ha) hq
  have mid := arrowOk (linkedOk hd s.hu s.hv ha hb) out
  have r := SourceProgram.Checked.succRow (fromEnv s.ctx) (needLive ok)
  have e := (raiseMove (succEq (Δ := Δ) a d)).eqTrans (raiseTag 2 _)
  refine Template.Row.cast ?_ (move (target d) u v e.symmEq (.refl q))
  exact ⟨_,applyRow s.ctx out (applyRow s.ctx mid f.check r.check) l.check⟩

end TermLink

end TimeTravelZF.Arithmetic.Certificate.SeedDenotation
