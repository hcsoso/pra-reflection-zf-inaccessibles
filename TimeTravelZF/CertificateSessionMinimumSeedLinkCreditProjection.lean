import TimeTravelZF.CertificateSessionMinimumSeedLinkCreditVector

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.Root
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open ClaimCode TreeScan
open Template (Row pairMove)
open ClaimCode.Matching (linksAt numbers)
open ClaimCode.Path (fromEnv packed component componentOk)
open ClaimCode.Path.ArithmeticRead (directValid)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {n : Nat} {Δ : List (Formula n)} {w g m i j k p d x y : Term n}
set_option maxHeartbeats 1250000

def chainLaw : Proof (n := 3) [] (.imp (.eq (.var 0) (.var 1))
    (.imp (.eq (.var 1) (.var 2)) (.eq (.var 0) (.var 2)))) :=
  .impIntro (.impIntro (Proof.eqTrans (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))))

def chain {z : Term n} (ctx : Proof Δ (envOk w g)) (hx : Proof Δ (expression w x))
    (hy : Proof Δ (expression w y)) (hz : Proof Δ (expression w z))
    (a : Row Δ w g (equals x y)) (b : Row Δ w g (equals y z)) : Row Δ w g (equals x z) := by
  have args : ∀ j, Proof Δ (expression w (Matching.headArgs x y z j)) :=
    fun j => Fin.cases hx (Fin.cases hy (Fin.cases hz (fun k => Fin.elim0 k))) j
  let law := Template.Standard.applyFixed (directValid args) (fromEnv ctx) chainLaw
  have out := equalsOk hx hz
  exact ⟨_,applyRow ctx out (applyRow ctx (arrowOk (equalsOk hy hz) out) law.check a.check) b.check⟩

def partialTuple (le : Proof Δ (lower w (baseWidth m))) (hi : Proof Δ (lower m i)) :
    Proof Δ (expression w (vec false m i)) :=
  ((((proveClaim m w .zero i).impElim (nilEnv w)).impElim le).impElim hi).conjRight.conjLeft

namespace Projection

open ClaimCode.Path (raised raisePair pairValid)
open Descent (room)

def count (j k : Term n) := Term.binary .add (.unary .succ k) j
def target (m d j k : Term n) :=
  equals (component j (raised d (vec false m (count j k)))) (raised d (entry m k))
def input (m w g d j k : Term n) :=
  Formula.conj (envOk (room w d) g) (.conj (lower w (baseWidth m)) (lower m (count j k)))
def extra (m w g d j k p : Term n) :=
  Formula.conj (input m w g d (.unary .succ j) k)
    (Assembly.checked p (room w d) g (target m d j k))

def vecMove (m : Term n) (e : Proof Δ (.eq i j)) :
    Proof Δ (.eq (vec false m i) (vec false m j)) :=
  mapTwo (.recNat seed (step false)) e (.refl m)

def front (d : Term n) (e : Proof Δ (.eq i (.unary .succ j))) (m : Term n) :
    Proof Δ (.eq (raised d (vec false m i))
      (Path.packed (raised d (entry m j)) (raised d (vec false m j)))) :=
  (mapTwo Substitution.raise (.refl _) ((vecMove m e).eqTrans (next false m j))).eqTrans
    (raisePair _ _ _)

def beginRow (h : Proof Δ (input m w g d .zero k)) :
    Row Δ (room w d) g (target m d .zero k) := by
  have s := addZero (Δ := Δ) (.unary .succ k)
  have l := replaceBound (.refl _) s h.conjRight.conjRight
  have a := entryOk h.conjRight.conjLeft l
  have b := partialTuple h.conjRight.conjLeft (withinPrev l)
  exact (Path.first (pairValid d a b) (fromEnv h.conjLeft)).cast
    (pairMove 1 (Path.componentMove .zero (front d s m)).symmEq (.refl _))

def nextRow (h : Proof Δ (extra m w g d j k p)) :
    Row Δ (room w d) g (target m d (.unary .succ j) k) := by
  have ctx := h.conjLeft.conjLeft
  have le := h.conjLeft.conjRight.conjLeft
  have s := addSucc (Δ := Δ) (.unary .succ k) j
  have lt := replaceBound (.refl _) s h.conjLeft.conjRight.conjRight
  have lk : Proof Δ (lower m (.unary .succ k)) :=
    extendBound (withinPrev lt) (withinOf (.refl (.binary .add (.unary .succ k) j)))
  have h₀ := entryOk le lk
  have ha := entryOk le lt
  have hb := partialTuple le (withinPrev lt)
  let v := pairValid d ha hb
  have hz := (pairValid d h₀ hb).valid 0 0
  have hx := componentOk (.unary .succ j) (appTwo .pairCode (v.valid 0 0) (v.valid 0 1))
  have hy := componentOk j (v.valid 0 1)
  let old : Row Δ (room w d) g (target m d j k) := ⟨p,h.conjRight⟩
  let joined := chain ctx hx hy hz (Path.later v (fromEnv ctx) j) old
  exact joined.cast (pairMove 1 (Path.componentMove (.unary .succ j) (front d s m)).symmEq (.refl _))

def baseInput := input (.var (n := 5) 0) (.var 1) (.var 2) (.var 3) .zero (.var 4)
def stepInput := extra (.var (n := 7) 2) (.var 3) (.var 4) (.var 5) (.var 0) (.var 6) (.var 1)
def baseRow := beginRow (show Proof [baseInput] baseInput from .logical (.premise .zero))
def stepRow := nextRow (show Proof [stepInput] stepInput from .logical (.premise .zero))
def params (m w g d k : Term n) : Fin 5 → Term n :=
  Fin.cases m (Fin.cases w (Fin.cases g (slots d k)))
def build (m w g d j k : Term n) :=
  Term.app (.recNat baseRow.programOf stepRow.programOf) (Fin.cases j (params m w g d k))

theorem subBuild {l : Nat} (σ : Fin n → Term l) :
    (build m w g d j k).subst σ =
      build (m.subst σ) (w.subst σ) (g.subst σ) (d.subst σ) (j.subst σ) (k.subst σ) := by
  unfold build
  rw [Term.subst]
  congr 1
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_
    (Fin.cases ?_ (fun a => Fin.elim0 a)))))) i <;> rfl

theorem subInput {l : Nat} (σ : Fin n → Term l) :
    (input m w g d j k).subst σ =
      input (m.subst σ) (w.subst σ) (g.subst σ) (d.subst σ) (j.subst σ) (k.subst σ) := by
  simp only [input,envOk,Descent.room,baseWidth,lower,count,Formula.subst,
    Term.subst_binary,Term.subst_unary,Term.subst_one]

theorem subTarget {l : Nat} (σ : Fin n → Term l) :
    (target m d j k).subst σ =
      target (m.subst σ) (d.subst σ) (j.subst σ) (k.subst σ) := by
  simp only [target,equals,component,Path.unary,Path.drop,raised,count,appCode,cons,
    Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,numberSubst,subVec,subEntry]

theorem subExtra {l : Nat} (σ : Fin n → Term l) :
    (extra m w g d j k p).subst σ =
      extra (m.subst σ) (w.subst σ) (g.subst σ) (d.subst σ) (j.subst σ) (k.subst σ) (p.subst σ) := by
  simp only [extra,Assembly.checked,Descent.room,seq,cons,Formula.subst,subInput,subTarget,
    Term.subst_binary,Term.subst_unary]

def law (m w g d j k : Term n) :=
  Formula.imp (input m w g d j k) (Assembly.checked (build m w g d j k) (room w d) g (target m d j k))

theorem subLaw {l : Nat} (σ : Fin n → Term l) :
    (law m w g d j k).subst σ =
      law (m.subst σ) (w.subst σ) (g.subst σ) (d.subst σ) (j.subst σ) (k.subst σ) := by
  simp only [law,Assembly.checked,Descent.room,seq,cons,Formula.subst,subInput,subTarget,subBuild,
    Term.subst_binary,Term.subst_unary]

def atZero (m w g d k : Term n) : Proof Δ (law m w g d .zero k) := by
  let σ := params m w g d k
  let A := input m w g d .zero k
  have h : Proof (A :: Δ) (baseInput.subst σ) := by
    rw [baseInput,subInput,Term.subst_zero]
    exact .logical (.premise .zero)
  have a := baseRow.runAt σ h
  simp only [subTarget,Term.subst_zero,Descent.room,Term.subst_binary] at a
  exact .impIntro ((mapOne (course Base.proofStep)
    (Proof.equation (.recZero baseRow.programOf stepRow.programOf σ))).eqTrans a)

def atNext (ih : Proof Δ (law m w g d j k)) : Proof Δ (law m w g d (.unary .succ j) k) := by
  let σ := params m w g d k
  let ρ : Fin 7 → Term n := Fin.cases j (Fin.cases (build m w g d j k) σ)
  let A := input m w g d (.unary .succ j) k
  have h : Proof (A :: Δ) A := .logical (.premise .zero)
  have l := withinPrev (replaceBound (.refl _) (addSucc _ _) h.conjRight.conjRight)
  have old := (PRA.under A ih).impElim (.conjIntro h.conjLeft (.conjIntro h.conjRight.conjLeft l))
  have t : Proof (A :: Δ) (stepInput.subst ρ) := by
    rw [stepInput,subExtra]
    exact .conjIntro h old
  have a := stepRow.runAt ρ t
  simp only [subTarget,Term.subst_unary,Descent.room,Term.subst_binary] at a
  exact .impIntro ((mapOne (course Base.proofStep)
    (Proof.equation (.recSucc baseRow.programOf stepRow.programOf σ j))).eqTrans a)

def verify (m w g d j k : Term n) : Proof Δ (law m w g d j k) := by
  let A := law (rise m) (rise w) (rise g) (rise d) (.var 0) (rise k)
  have r : Proof Δ (.all A) := by
    refine .induction A (.imp (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))) (.eq _ _)) ?_ ?_
    · simp only [A,Formula.instantiate,subLaw,dropRise,Term.subst,Fin.cases_zero]
      exact atZero m w g d k
    · simp only [A,atSuccessor,subLaw,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (atNext (m := rise m) (j := .var 0) (w := rise w) (g := rise g)
        (d := rise d) (k := rise k) (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,subLaw,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim j r

def project (ctx : Proof Δ (envOk (room w d) g)) (le : Proof Δ (lower w (baseWidth m)))
    (lt : Proof Δ (lower m (.unary .succ j))) :
    Row Δ (room w d) g (equals (component j (raised d (tuple m))) (raised d (arg j))) := by
  let k := Term.binary .sub m (.unary .succ j)
  have e : Proof Δ (.eq (count j k) m) := (succAdd k j).eqTrans
    ((mapOne .succ (addComm k j)).eqTrans ((succAdd j k).symmEq.eqTrans lt))
  have r := (verify m w g d j k).impElim (.conjIntro ctx
    (.conjIntro le (withinOf ((addZero _).eqTrans e))))
  have b : Proof Δ (.eq (entry m k) (arg j)) := mapTwo .nodeCode (.refl _) (mapOne .succ
    (mapOne .succ ((mapTwo .sub e.symmEq (.refl _)).eqTrans (cancelFirst _ _))))
  exact Row.cast ⟨_,r⟩ (pairMove 1
    (Path.componentMove j (mapTwo Substitution.raise (.refl _) (vecMove m e)))
    (mapTwo Substitution.raise (.refl _) b))

end Projection

def project (ctx : Proof Δ (envOk w g)) (le : Proof Δ (lower w (baseWidth m)))
    (lt : Proof Δ (lower m (.unary .succ j))) :
    Row Δ w g (equals (component j (tuple m)) (arg j)) := by
  have eq := addZero (Δ := Δ) w
  have c : Proof Δ (envOk (Descent.room w .zero) g) :=
    (mapTwo Context.valid (.refl g) eq).eqTrans ctx
  let p := (Projection.project c le lt).cast
    (pairMove 1 (Path.componentMove j (Walk.raisedZero _)) (Walk.raisedZero _))
  exact ⟨_,p.check.eqTrans (mapTwo .nodeCode eq (.refl _))⟩

def read (ctx : Proof Δ (envOk w g)) (le : Proof Δ (lower w (baseWidth m)))
    (lt : Proof Δ (lower m (.unary .succ j))) :
    Row Δ w g (equals (Matching.lookup j (numbers (frame m))) (arg j)) := by
  have v := vectors ctx le
  have hf := v.conjLeft
  have hy := v.conjRight.conjLeft
  have a := variableOk (extendBound le (incBound (incBound lt)))
  exact chain ctx (Matching.lookupOk j hf) (componentOk j hy) a
    (Matching.select (Matching.ready hf hy) ctx (matched ctx le) lt) (project ctx le lt)


end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields.Root
