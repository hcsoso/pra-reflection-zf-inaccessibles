import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineCarry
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

open TupleCode (combine build)
variable {u l r : Term n}

def general {C : Formula n} (free : QuantifierFree C) (s t u : Term n)
    (r : Row [C.subst (input n)] (s.subst (input n)) (t.subst (input n)) (u.subst (input n)))
    (h : Proof Δ C) : Row Δ s t u := by
  have p := invoke free s t u r Term.var (show Proof Δ _ from (Formula.subst_var C).symm ▸ h)
  simpa only [Term.subst_var] using p

def binder (i b c : Term n) :=
  Pattern.form (direct (four i b c i)) (Layers.principal (Tuple.actual (.var 0)) (.var 1) (.var 2))

theorem binderEq (i b c t : Term 2) :
    binder i b c = Pattern.form (direct (four i b c t))
      (Layers.principal (Tuple.actual (.var 0)) (.var 1) (.var 2)) := by
  let a := Term.binary .contextMember (.var (n := 4) 2) (rendered (TupleCode.frame (.var 0) (.var 1)))
  have e : a.subst Unary.omitLast = a := by
    simp only [a,TupleCode.frame,Script.Counter.block,TreeScan.existsCode,sourceJoin,joinCode,tagTerm,Pattern.substNum,rendered,Term.subst_binary,Term.subst_unary]
    rfl
  have h := congr (congrArg (fun x => equals x) (Unary.drop i b c i t a e))
    (Unary.drop i b c i t .one (by rw [Term.subst_one]))
  exact h

theorem buildEq (i b c t : Term 2) :
    build i b c = Pattern.expr (four i b c t) (Tuple.extendCtx (.var 0) (.var 1) (.var 2)) :=
  Unary.drop i b c i t _ (TupleCode.extendSub _ _ _ _)

def bindInput (w g u i b c t p r : Term n) :=
  Formula.conj (envOk w g) (.conj (symbolOk (.numeral 3) u)
    (.conj (expression w i) (.conj (expression w b) (.conj (expression w c) (.conj (expression w t)
      (.conj (Assembly.checked p w g (binder i b c)) (Assembly.checked r w g (read u t (build i b c)))))))))

def bindStep {I L R : Term 2} (h : Proof Γ (bindInput W G U I B C A L R)) :
    Row Γ W G (read U (combine I B C A) C) := by
  let a := h.conjRight.conjRight
  let b := a.conjRight
  let c := b.conjRight
  let t := c.conjRight
  let ok := fourOk a.conjLeft b.conjLeft c.conjLeft t.conjLeft
  let pos : Row Γ W G (binder I B C) := ⟨_,t.conjRight.conjLeft⟩
  let sub : Row Γ W G (read U A (build I B C)) := ⟨_,t.conjRight.conjRight⟩
  rw [binderEq I B C A] at pos
  rw [buildEq I B C A] at sub
  exact Layers.bindAt h.conjLeft h.conjRight.conjLeft ok (.var 0) (.var 1) (.var 2) (.var 3) pos sub

theorem subBinder (σ : Fin n → Term m) :
    (binder i b c).subst σ = binder (i.subst σ) (b.subst σ) (c.subst σ) := by
  rw [binder,Rename.plain,Sequence.fourSub]
  rfl

theorem subBuild (σ : Fin n → Term m) :
    (build i b c).subst σ = build (i.subst σ) (b.subst σ) (c.subst σ) := by
  rw [TupleCode.build,Pattern.substExpr,Sequence.fourSub]
  rfl

theorem subCombine (σ : Fin n → Term m) :
    (combine i b c t).subst σ = combine (i.subst σ) (b.subst σ) (c.subst σ) (t.subst σ) := by
  rw [combine,Pattern.substExpr,Sequence.fourSub]
  rfl

def bind (ctx : Proof Δ (envOk w g)) (sym : Proof Δ (symbolOk (.numeral 3) u))
    (hi : Proof Δ (expression w i)) (hb : Proof Δ (expression w b))
    (hc : Proof Δ (expression w c)) (ht : Proof Δ (expression w t))
    (pos : Row Δ w g (binder i b c)) (sub : Row Δ w g (read u t (build i b c))) :
    Row Δ w g (read u (combine i b c t) c) := by
  let C := bindInput w g u i b c t pos.code sub.code
  have free : QuantifierFree C := .conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _)
    (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))))))
  have h : Proof Δ C := .conjIntro ctx (.conjIntro sym (.conjIntro hi (.conjIntro hb
    (.conjIntro hc (.conjIntro ht (.conjIntro pos.check sub.check))))))
  refine general free _ _ _ ?_ h
  simp only [C,bindInput,envOk,symbolOk,expression,Assembly.checked,seq,cons,subBinder,subBuild,
    subRead,subCombine,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,numberSubst]
  exact bindStep (.logical (.premise .zero))

end Carry
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
