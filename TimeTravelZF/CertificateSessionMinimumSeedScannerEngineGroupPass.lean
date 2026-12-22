import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineGroupTerminal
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
namespace Links
variable {Γ : List (Formula 2)} {W G X Y Z U A B C : Term 2}

open TreeScan Lowering

open PathFold.Packed
open PRA.Specialize
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {n m : Nat} {Δ : List (Formula n)} {w g a b c i d t p x y j : Term n}

open Carry (read wide number moveWide moveRead subRead subWide general exprPair wideEq)
open TreeScan.Travel.Inputs
open RootCut (four)
open Literal (terminalCheck)
variable {u l r : Term n}

def joined (a b c t : Term n) := GroupCode.operation Assemble.withTail a b c t

theorem subMinus (σ : Fin n → Term m) :
    (minus a).subst σ = minus (a.subst σ) := by
  rw [minus,Pattern.substExpr,Carry.slotsSub]
  rfl

theorem subHas (σ : Fin n → Term m) :
    (has a c).subst σ = has (a.subst σ) (c.subst σ) := by
  rw [has,Rename.plain,Carry.slotsSub]
  rfl

theorem subFits (σ : Fin n → Term m) :
    (fits a c).subst σ = fits (a.subst σ) (c.subst σ) := by
  rw [fits,Rename.plain,Carry.slotsSub]
  rfl

theorem subOp {f : Term 4 → Term 4 → Term 4 → Term 4 → Term 4} (σ : Fin n → Term m) :
    (GroupCode.operation f a b c t).subst σ =
      GroupCode.operation f (a.subst σ) (b.subst σ) (c.subst σ) (t.subst σ) := by
  rw [GroupCode.operation,Pattern.substExpr,Sequence.fourSub]
  rfl

def demand (w g u a b c t p q r : Term n) :=
  Formula.conj (envOk w g) (.conj (symbolOk (.numeral 3) u)
    (.conj (expression w a) (.conj (expression w b) (.conj (expression w c) (.conj (expression w t)
      (.conj (Assembly.checked p w g (has a c)) (.conj (Assembly.checked q w g
        (has (minus (GroupCode.join a b)) c)) (Assembly.checked r w g (Carry.read u t (denied b c))))))))))

def applyLink {L M N : Term 2} (h : Proof Γ (demand W G U A B C X L M N)) :
    Row Γ W G (Carry.read U (joined A B C X) C) := by
  let v := four A B C X
  let a := h.conjRight.conjRight
  let b := a.conjRight
  let c := b.conjRight
  let t := c.conjRight
  let ok := fourOk a.conjLeft b.conjLeft c.conjLeft t.conjLeft
  let yes : Row Γ W G (has A C) := ⟨_,t.conjRight.conjLeft⟩
  let no : Row Γ W G (has (minus (GroupCode.join A B)) C) := ⟨_,t.conjRight.conjRight.conjLeft⟩
  let sub : Row Γ W G (Carry.read U X (denied B C)) := ⟨_,t.conjRight.conjRight.conjRight⟩
  have en : has (minus (joint A B)) C = neg v (joinCode 9 (.var 0) (.var 1)) (.var 2) := by
    change has (minus (joint (Pattern.expr v (.var 0)) (Pattern.expr v (.var 1))))
      (Pattern.expr v (.var 2)) = _
    rw [jointEq,minusEq,hasEq]
    rfl
  have es : denied B C = Pattern.expr v (deniedCtx (.var 1) (.var 2)) := deniedEq v (.var 1) (.var 2)
  rw [es] at sub
  exact link h.conjLeft h.conjRight.conjLeft ok (.var 0) (.var 1) (.var 2) (.var 3)
    ((congrArg (Row Γ W G) (hasEq v (.var 0) (.var 2))).mp yes)
    ((congrArg (Row Γ W G) en).mp (no.cast (moveHas (moveMinus (jointCode A B)) (.refl _)))) sub

def pass (ctx : Proof Δ (envOk w g)) (sym : Proof Δ (symbolOk (.numeral 3) u))
    (ha : Proof Δ (expression w a)) (hb : Proof Δ (expression w b))
    (hc : Proof Δ (expression w c)) (ht : Proof Δ (expression w t))
    (yes : Row Δ w g (has a c)) (no : Row Δ w g (has (minus (GroupCode.join a b)) c))
    (sub : Row Δ w g (Carry.read u t (denied b c))) :
    Row Δ w g (Carry.read u (joined a b c t) c) := by
  let C := demand w g u a b c t yes.code no.code sub.code
  have free : QuantifierFree C := .conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _)
    (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))))))
  have h : Proof Δ C := .conjIntro ctx (.conjIntro sym (.conjIntro ha (.conjIntro hb
    (.conjIntro hc (.conjIntro ht (.conjIntro yes.check (.conjIntro no.check sub.check)))))))
  refine general free _ _ _ ?_ h
  simp only [C,demand,envOk,symbolOk,expression,Assembly.checked,seq,cons,joined,denied,GroupCode.join,
    subRead,subOp,subHas,subMinus,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_one,numberSubst]
  exact applyLink (.logical (.premise .zero))

end Links
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
