import TimeTravelZF.CertificateSessionMinimumSeedScannerCursor
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.CompileTerm.Checked
open Program PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel.Agreement hiding project
open Script.Scan (nonzeroTerm liveEq needLive needOne)
open Indexed (X W fetch scan)
open Descent (source depth normalize give take)
open TreeScan.Travel.Inputs.Test (correct)
variable {n : Nat} {Δ : List (Formula n)} {x y z a b w m i d v : Term n}
variable {s f g : Program 2}
set_option maxHeartbeats 650000
open Lifting (appShape appParts appBound termCases classify count listEq listTail moveCount)

open ClaimCode.Path (vectorCons vectorNil vectorMove appMove)
open TreeScan.Travel (cat catCons catNil fst snd)
open Walk (Action)
variable {p t u r : Term n}

open TreeScan.Travel (snoc snocNil snocCons pair size)
namespace Cursor
open Template (Row pairMove)
variable {g₀ : Term n}

def tree (a b x : Term n) := appCode a b x
def start (w a b x : Term n) := call w (tree a b x)
def body (w i x : Term n) := cat (pre i x) (image w (post i x))
def goal (w a b x i : Term n) := equals (start w a b x) (appCode a b (body w i x))
def index (w g₀ x : Term n) := WidthScan.key x (pair w g₀)
def proofAt (w g₀ a b x m i : Term n) :=
  Term.ternary .readTable (index w g₀ (tree a b x)) m (index w g₀ (atHead (post i x)))
def ready (w g₀ a b x : Term n) :=
  Formula.conj (envOk w g₀) (expression w (tree a b x))
def evidence (w g₀ a b x m i : Term n) :=
  let t := atHead (post i x)
  Assembly.checked (proofAt w g₀ a b x m i) w g₀ (equals (call w t) t)
def next (w g₀ a b x m i p : Term n) :=
  Formula.conj (ready w g₀ a b x) (.conj (state i x) (.conj (lower (size x) (.unary .succ i))
    (.conj (Assembly.checked p w g₀ (goal w a b x i)) (evidence w g₀ a b x m i))))

def imageMove (w : Term n) (e : Proof Δ (.eq x y)) :
    Proof Δ (.eq (image w x) (image w y)) :=
  mapTwo Base.Equations.rows (mapOne .rightCode (mapTwo (scan CompileTerm.step) e (.refl _))) (.refl _)

def unroll (w : Term n) (h : Proof Δ (state i x)) (lt : Proof Δ (lower (size x) (.unary .succ i))) :
    Proof Δ (.eq (body w i x) (cat (pre i x) (cons (call w (atHead (post i x)))
      (image w (atTail (post i x)))))) :=
  mapTwo Lists.append (.refl _) ((imageMove w (splitPost lt h)).eqTrans (imageCons _ _ _))

def roll (w : Term n) (h : Proof Δ (state i x)) (lt : Proof Δ (lower (size x) (.unary .succ i))) :
    Proof Δ (.eq (body w (.unary .succ i) x) (cat (pre i x) (cons (atHead (post i x))
      (image w (atTail (post i x)))))) :=
  (mapTwo Lists.append (preNext i x) (imageMove w (suffixNext (i := i) (g := x) (splitPost lt h)))).eqTrans
    (rotate _ _ _)

def tailValid (h : Proof Δ (state i x)) (l : Proof Δ (argsOk w x a)) :
    Proof Δ (nonzeroTerm (count (post i x) w)) :=
  (tailLaw.prove tailRules (pre i x) w (post i x)).conjRight.impElim
    (liveEq ((moveCount w h.conjLeft).eqTrans l).symmEq (.succNotZero _))

def bodyOk (h : Proof Δ (state i x)) (l : Proof Δ (argsOk w x a)) :
    Proof Δ (argsOk w (body w i x) a) :=
  (carry _ ((imageLength _ _).impElim (tailValid h l))).eqTrans
    ((moveCount w h.conjLeft).eqTrans l)

def firstRow (h : Proof Δ (ready w g₀ a b x)) : Row Δ w g₀ (goal w a b x .zero) := by
  have e := (mapTwo Lists.append (preNil (Δ := Δ) x) (imageMove w (suffixZero x))).eqTrans (catNil _)
  exact (appRow h.conjLeft h.conjRight).cast (pairMove 1 (.refl _) (appMove a b e.symmEq))

def nextRow (h : Proof Δ (next w g₀ a b x m i p)) :
    Row Δ w g₀ (goal w a b x (.unary .succ i)) := by
  have ok := h.conjLeft.conjRight
  have args := (appParts ok).conjRight
  have s := h.conjRight.conjLeft
  have lt := h.conjRight.conjRight.conjLeft
  have l := unroll w s lt
  have r := roll w s lt
  have lh := (moveCount w l.symmEq).eqTrans (bodyOk s args)
  have rh := (moveCount w r.symmEq).eqTrans (bodyOk (advance lt s) args)
  let old : Row Δ w g₀ (goal w a b x i) := ⟨_,h.conjRight.conjRight.conjRight.conjLeft⟩
  let result := stepRow h.conjLeft.conjLeft (RootCode.applyOk (valid ok) 0) (appParts ok).conjLeft
    lh rh ⟨_,h.conjRight.conjRight.conjRight.conjRight⟩
    (old.cast (pairMove 1 (.refl _) (appMove a b l)))
  exact result.cast (pairMove 1 (.refl _) (appMove a b r.symmEq))
end Cursor
end TimeTravelZF.Arithmetic.Certificate.CompileTerm.Checked
