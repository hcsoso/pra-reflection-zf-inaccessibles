import TimeTravelZF.CertificateSessionMinimumSeedScannerEngineLeastLink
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

open Quote (Link call)
open TupleCode (first rest)
open Sequence (state)
namespace Inherit
variable {s : Term n}

def lift (a : Term n) := call Commute.targetLift (fun _ : Fin 1 => a)

structure Family where
  value : ∀ {m : Nat}, Term m → Term m → Term m
  left : ∀ {m : Nat}, Term m → Term m → Term m → Term m → Term m
  right : ∀ {m : Nat}, Term m → Term m → Term m → Term m → Term m
  subValue : ∀ {m k : Nat} {x i : Term m} (σ : Fin m → Term k),
    (value x i).subst σ = value (x.subst σ) (i.subst σ)
  subPermit : ∀ {m k : Nat} {w g x p : Term m} (σ : Fin m → Term k),
    (Formula.eq (left w g x p) (right w g x p)).subst σ =
      .eq (left (w.subst σ) (g.subst σ) (x.subst σ) (p.subst σ))
        (right (w.subst σ) (g.subst σ) (x.subst σ) (p.subst σ))
  valid : ∀ {m : Nat} {Δ : List (Formula m)} {w x : Term m}, Proof Δ (expression w x) →
    ∀ i : Term m, Proof Δ (expression w (value x i))
  link : ∀ {m : Nat} {Δ : List (Formula m)} {w g x p : Term m}, Proof Δ (envOk w g) →
    Proof Δ (expression w x) → Proof Δ (.eq (left w g x p) (right w g x p)) →
    ∀ i : Term m, Link Δ w g (lift (value x i)) (value x (.unary .succ i))

def fixed (env : Proof Δ (envOk w g)) (hi : Proof Δ (expression w i))
    (hb : Proof Δ (expression w b)) (hc : Proof Δ (expression w c))
    (ha : Proof Δ (expression w a)) (h : Row Δ w g (has a c)) :
    Row Δ w g (has (lift a) (TupleCode.build i b c)) := by
  let v := four i b c a
  have ok : ∀ j, Proof Δ (expression w (v j)) :=
    Fin.cases hi (Fin.cases hb (Fin.cases hc (Fin.cases ha (fun j => Fin.elim0 j))))
  let t := Tuple.extendCtx (.var (n := 4) 0) (.var 1) (.var 2)
  let y := Term.unary Commute.targetLift (.var (n := 4) 3)
  have law : Proof [] (.imp (present (.var 2) (.var 3)) (present t y)) :=
    .impIntro (Tuple.inheritAt _ _ (.refl _) (.logical (.premise .zero)))
  let q := via env ok (Template.Standard.applyFixed (directValid ok) (ClaimCode.Path.fromEnv env) law)
    ((congrArg (Row Δ w g) (hasEq v (.var 3) (.var 2))).mp h)
  have e : TupleCode.build i b c = Pattern.expr v t := by
    let σ := four (.var (n := 4) 0) (.var 1) (.var 2) (.var 0)
    have k : t.subst σ = t := TupleCode.extendSub _ _ _ _
    exact (onFour v (.var 0) (.var 1) (.var 2) (.var 0) t).trans (congrArg (Pattern.expr v) k)
  rw [e]
  exact (congrArg (Row Δ w g) (hasEq v y t)).mpr q

variable (scan : Family)
def target (u d b c t i : Term n) := has (scan.value u i) (Carry.current d b c (.binary .add t i))
def start (g u d b c t p : Term n) :=
  Formula.conj (envOk (.unary .succ d) g) (.conj (expression (.unary .succ d) u)
    (.conj (Sequence.prepared d b c) (.conj (Internal.lower d t)
      (.eq (scan.left (.unary .succ d) g u p) (scan.right (.unary .succ d) g u p)))))

def step (i s g u d b c t p : Term n) :=
  Formula.conj (start scan g u d b c t p) (.conj (Internal.lower d (.binary .add t (.unary .succ i)))
    (Assembly.checked s (.unary .succ d) g (target scan u d b c t i)))

def wind (h : Proof Δ (step scan i s g u d b c t p)) :
    Row Δ (.unary .succ d) g (target scan u d b c t (.unary .succ i)) := by
  let env := h.conjLeft.conjLeft
  let ok := h.conjLeft.conjRight
  let ready := ok.conjRight.conjLeft
  let lt := TreeScan.replaceBound (.refl _) (addSucc t i) h.conjRight.conjLeft
  let z := ((Sequence.pass _ _ _ _).impElim ready).impElim (withinPrev lt)
  let hi := Sequence.advanceInput z lt
  let hb := Sequence.advanceBody ready z lt
  let hc := z.conjRight.conjRight
  let prev : Row Δ (.unary .succ d) g (target scan u d b c t i) := ⟨_,h.conjRight.conjRight⟩
  let r := fixed env hi hb hc (scan.valid ok.conjLeft i) prev
  let p := Quote.Embed.Least.changeHas env (Sequence.buildOk hi hb hc)
    (scan.link env ok.conjLeft ok.conjRight.conjRight.conjRight i) r
  exact p.cast (moveHas (.refl _) ((Carry.moveCurrent (d := d) (b := b) (c := c) (addSucc t i)).eqTrans
    (Carry.advanceCtx _ _ _ _)).symmEq)

def stepInput := step scan (.var (n := 10) 0) (.var 1) (.var 3) (.var 4) (.var 5) (.var 6)
  (.var 7) (.var 8) (.var 9)
def rule := wind scan (show Proof [stepInput scan] (stepInput scan) from .logical (.premise .zero))

end Inherit
end Links
end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.SeedScanner
