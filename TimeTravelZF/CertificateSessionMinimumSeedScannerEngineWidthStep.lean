import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineWidth
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
open Program Stopping PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction Inaccessible.Induction.Provenance
open Restart.Cutoff.Guarded
open ClaimCode.Path.ArithmeticRead (direct directValid)
open TreeScan.Travel.Agreement
open Script.Scan (nonzeroTerm liveEq)
open Template (Row pairMove)
open Transfer Aux Aux.Replay
open Safe
open ScannerCode (fixedP)
open RootCut (four)
set_option maxRecDepth 9000
set_option maxHeartbeats 90000
set_option pp.maxSteps 120
namespace Carry
variable {Γ : List (Formula 2)} {W G X Y Z U A B C : Term 2}

open TreeScan Lowering

open PathFold.Packed
open PRA.Specialize
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {n m : Nat} {Δ : List (Formula n)} {w g a b c i d t p x y j : Term n}

def data5 (i b c t d : Term n) : Fin 5 → Term n := Fin.cases d (four i b c t)

theorem dataPick (i b c t d : Term n) :
    TupleCode.combine i b c t = Pattern.expr (data5 i b c t d)
      (Tuple.bind (.var 1) (.var 2) (.var 3) (.var 4)) := by
  let σ := four (.var (n := 5) 1) (.var 2) (.var 3) (.var 4)
  let l := Tuple.bind (.var (n := 4) 0) (.var 1) (.var 2) (.var 3)
  have e : l.subst σ = Tuple.bind (.var 1) (.var 2) (.var 3) (.var 4) := TupleCode.bindSub _ _ _ _ _
  rw [← e,plugged]
  unfold TupleCode.combine
  congr 1
  funext j
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun u => Fin.elim0 u)))) j <;> rfl

def bindWidth (ctx : Proof Δ (envOk w g))
    (hi : Proof Δ (expression w i)) (hb : Proof Δ (expression w b))
    (hc : Proof Δ (expression w c)) (ht : Proof Δ (expression w t))
    (h : Row Δ w g (wide t (number (.unary .succ d)))) :
    Row Δ w g (wide (TupleCode.combine i b c t) (number d)) := by
  let v := data5 i b c t (number d)
  have ok : ∀ j, Proof Δ (expression w (v j)) :=
    Fin.cases (numeralOk w d) (Fin.cases hi (Fin.cases hb (Fin.cases hc (Fin.cases ht (fun j => Fin.elim0 j)))))
  let r := directValid ok
  let law := Layers.bindWidth (.var (n := 5) 1) (.var 2) (.var 3) (.var 4) (.var 0)
  let p := Template.Standard.applyFixed r (ClaimCode.Path.fromEnv ctx) law
  let f := WidthScan.valid (Tuple.bind (.var (n := 5) 1) (.var 2) (.var 3) (.var 4)) (.var 0)
  let h₀ := h.cast (moveWide (.refl _) (numberSucc d))
  have hh : Row Δ w g (wide (Pattern.expr v (.var 4)) (Pattern.expr v (.unary .succ (.var 0)))) := h₀
  rw [wideEq] at hh
  have u : Row Δ w g (Pattern.form (direct v) f) := ⟨_,applyRow ctx (Pattern.formProof r.valid f) p.check hh.check⟩
  unfold f at u
  rw [← wideEq] at u
  rw [dataPick i b c t (number d)]
  exact u

theorem oneEq (x : Term 2) : wide x (Bundle.one 2) = Unary.arityOne x := by
  let v := fun _ : Fin 1 => x
  have e : Pattern.expr v .one = Bundle.one 2 := by
    change Pattern.expr v (.one (n := 1)) = Pattern.expr (fun j : Fin 0 => Fin.elim0 j) .one
    rfl
  rw [← e]
  exact wideEq v (.var 0) .one

end Carry
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
