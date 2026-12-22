import TimeTravelZF.CertificateSessionMinimumSeedDenotationUnary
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

def binaryLaw (k : Bool) (d u v a b x y q : Term n) : Proof Δ
    (.imp (.eq q (joinCode (Partial.key k) b y))
      (.imp (link d u v a b) (.imp (link d u v x y) (link d u v (joinCode (Partial.key k) a x) q)))) := by
  refine .impIntro (.impIntro (.impIntro ?_))
  exact (binary (d := d) (u := u) (v := v) (a := a) (b := b) (x := x) (y := y) k
    (.logical (.premise (.succ .zero))) assumeEq).eqTrans
    (mapTwo Partial.closeCode (PRA.under _ (PRA.under _ assumeEq)).symmEq (.refl _))

def addRow (s : Scope Δ (size m) g m u v)
    (ok : Proof Δ (inTerm (room m d) (split (.numeral 3) a b)))
    (l : Row Δ (size m) g (goal d u v a)) (r : Row Δ (size m) g (goal d u v b)) :
    Row Δ (size m) g (goal d u v (split (.numeral 3) a b)) := by
  let q := quotedTerm (split (.numeral 3) a b)
  let xs : Fin 8 → Term n := Fin.cases q (seven (target d) u v
    (Walk.raised 1 (arithmetic a d)) (quotedTerm a) (Walk.raised 1 (arithmetic b d)) (quotedTerm b))
  have hd := numeralOk (Δ := Δ) (size m) d
  have hq := quoteOk (size m) ok
  have c := Bounds.splitAt (Bounds.plusEq a b) ok
  have ha := raiseOk (termProof m d c.conjLeft)
  have hb := raiseOk (termProof m d c.conjRight)
  have hx := quoteOk (size m) c.conjLeft
  have hy := quoteOk (size m) c.conjRight
  have valid : ∀ i, Proof Δ (expression (size m) (xs i)) :=
    Fin.cases hq (Fin.cases hd (Fin.cases s.hu (Fin.cases s.hv (Fin.cases ha
      (Fin.cases hx (Fin.cases hb (Fin.cases hy (fun k => Fin.elim0 k))))))))
  let L := binaryLaw (n := 8) (Δ := []) false (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 0)
  have f := Template.Standard.applyFixed (directValid valid) (fromEnv s.ctx) L
  have out := linkedOk hd s.hu s.hv (standardOk 3 (pairOk ha hb)) hq
  have last := arrowOk (linkedOk hd s.hu s.hv hb hy) out
  have mid := arrowOk (linkedOk hd s.hu s.hv ha hx) last
  have z := SourceProgram.Checked.addRow (fromEnv s.ctx) (needLive ok)
  have e := (raiseMove (addEq (Δ := Δ) a b d)).eqTrans
    ((raiseTag 3 _).eqTrans (standardMove 3 (raisePair _ _)))
  refine Template.Row.cast ?_ (move (target d) u v e.symmEq (.refl q))
  exact ⟨_,applyRow s.ctx out (applyRow s.ctx last (applyRow s.ctx mid f.check z.check) l.check) r.check⟩

def mulRow (s : Scope Δ (size m) g m u v)
    (ok : Proof Δ (inTerm (room m d) (split (.numeral 4) a b)))
    (l : Row Δ (size m) g (goal d u v a)) (r : Row Δ (size m) g (goal d u v b)) :
    Row Δ (size m) g (goal d u v (split (.numeral 4) a b)) := by
  let q := quotedTerm (split (.numeral 4) a b)
  let xs : Fin 8 → Term n := Fin.cases q (seven (target d) u v
    (Walk.raised 1 (arithmetic a d)) (quotedTerm a) (Walk.raised 1 (arithmetic b d)) (quotedTerm b))
  have hd := numeralOk (Δ := Δ) (size m) d
  have hq := quoteOk (size m) ok
  have c := Bounds.splitAt (Bounds.timesEq a b) ok
  have ha := raiseOk (termProof m d c.conjLeft)
  have hb := raiseOk (termProof m d c.conjRight)
  have hx := quoteOk (size m) c.conjLeft
  have hy := quoteOk (size m) c.conjRight
  have valid : ∀ i, Proof Δ (expression (size m) (xs i)) :=
    Fin.cases hq (Fin.cases hd (Fin.cases s.hu (Fin.cases s.hv (Fin.cases ha
      (Fin.cases hx (Fin.cases hb (Fin.cases hy (fun k => Fin.elim0 k))))))))
  let L := binaryLaw (n := 8) (Δ := []) true (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 0)
  have f := Template.Standard.applyFixed (directValid valid) (fromEnv s.ctx) L
  have out := linkedOk hd s.hu s.hv (standardOk 4 (pairOk ha hb)) hq
  have last := arrowOk (linkedOk hd s.hu s.hv hb hy) out
  have mid := arrowOk (linkedOk hd s.hu s.hv ha hx) last
  have z := SourceProgram.Checked.mulRow (fromEnv s.ctx) (needLive ok)
  have e := (raiseMove (mulEq (Δ := Δ) a b d)).eqTrans
    ((raiseTag 4 _).eqTrans (standardMove 4 (raisePair _ _)))
  refine Template.Row.cast ?_ (move (target d) u v e.symmEq (.refl q))
  exact ⟨_,applyRow s.ctx out (applyRow s.ctx last (applyRow s.ctx mid f.check z.check) l.check) r.check⟩

end TermLink

end TimeTravelZF.Arithmetic.Certificate.SeedDenotation
