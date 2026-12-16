import TimeTravelZF.SeparateRender

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Separate
open Script.Scan ZF.Bisimulation Lowering Witness
open Source.Family (arg lawP atom comparisonP)
open Source.Schema (selectP selectMatrix liftRaw extract single)
open Source.Skeleton (selectRaw)
open Source.Clause (extend renderP)
local notation "C" => Source.Matrix.cons

variable {a b x y d k : Term n} {xs : Fin 2 → Term n}
variable {p u v g h f l : Program 2} {q : Program 3}

def goal (v : Program 2) := single (fixed 8 v)
def childCtx (u h : Program 2) := extend (fixed 10 h) (single u)
def child (u v h l : Program 2) :=
  Source.Clause.openP h (constNat 2 0) (childCtx u h)
    (Source.weakenP l (extend (bodyP v) (childCtx u h)))

def bodyEq (e : Proof Δ (.eq (.app v xs) (tagTerm 10 a))) :
    Proof Δ (.eq (.app (bodyP v) xs) a) := (moreEq e).eqTrans (tailEq _ _)

def moveHead (e : Proof Δ (.eq (.app u xs) (.app v xs))) (mem : Proof Δ (Has xs g v)) :
    Proof Δ (Has xs g u) := memTransport (.refl _) e mem

def pull (ok : Proof Δ (Checked q xs p (goal (fixed 10 u)))) :
    Proof Δ (.eq (.app (extract p) xs) (.app u xs)) := by
  have e := (unaryComp .rightCode _ xs (unaryComp .rightCode _ xs
    (firstEq (Proof.refl (Δ := Δ) (.app p xs))))).eqTrans (Single.rawContext ok)
  have h := Close.singletonEq (fixedEq 8 (fixedEq 10 (Proof.refl (Δ := Δ) (.app u xs))))
  have v := (firstEq (e.eqTrans h)).eqTrans (headEq _ _)
  exact (moreEq ((moreEq v).eqTrans (tailEq _ _))).eqTrans (tailEq _ _)

def openChild (paths : Compare.BinderPaths q) (two : Includes (Keep.rule 2) q)
    (ex : Proof Δ (.eq (.app u xs) (.app f xs)))
    (b : Proof Δ (.eq (.app (bodyP v) xs) (.app g xs)))
    (inst : Proof Δ (.eq (Inst.result (.app h xs) .zero) (.app (bodyP v) xs)))
    (ok : Proof Δ (Checked q xs l (C f (goal g)))) :
    Proof Δ (Checked q xs (child u v h l) (childCtx u h)) := by
  let t := extend (bodyP v) (childCtx u h)
  have pos : Proof Δ (Has xs t f) := moveHead ex.symmEq (later _ (later _ (here xs _ _)))
  have neg : Proof Δ (Has xs t (fixed 8 g)) :=
    moveHead ((fixedEq 8 b.symmEq).eqTrans (fixedEq 8 (Proof.refl _)).symmEq) (here xs _ _)
  exact instantiate (j := 0) paths (here xs (fixed 8 (fixed 10 h)) _) inst
    (keep two (add pos (add neg (done xs t))) ok)

def bridge (extra : Program 3) {w : Program 2}
    (pos : Proof Δ (.eq (.app u xs) (.app f xs)))
    (b : Proof Δ (.eq (.app (bodyP v) xs) (.app g xs)))
    (inst : Proof Δ (.eq (Inst.result (.app h xs) .zero) (.app (bodyP v) xs)))
    (shift : Shift Δ xs (C (fixed 10 u) (goal v)) (C w (goal (fixed 10 h))))
    (raw : Proof Δ (Checked (checker extra) xs p (goal (fixed 10 f))))
    (ok : Proof Δ (Checked (checker extra) xs l (C f (goal g)))) :
    Proof Δ (Checked (checker extra) xs (Source.Schema.bridge u w v h p l) (goal v)) := by
  let t := C u (C w (goal (fixed 10 h)))
  let z := C (fixed 8 (fixed 10 u)) (goal v)
  have path := paths extra
  have two := book extra 2 (by decide) (by decide)
  have sub : Proof Δ (Sub xs t 2 (childCtx u h)) :=
    add (later _ (later _ (here xs _ _))) (add (here xs _ _) (done xs _))
  have eq := (fixedEq 8 (fixedEq 10 pos.symmEq)).eqTrans
    (fixedEq 8 (fixedEq 10 (Proof.refl _))).symmEq
  have sub' : Proof Δ (Sub xs z 1 (goal (fixed 10 f))) :=
    add (moveHead eq (here xs _ _)) (done xs _)
  exact Witness.cut path.toPaths
    (witness path (here xs (fixed 10 u) _) shift
      (keep two sub (openChild path two pos b inst ok)))
    (keep (book extra 1 (by decide) (by decide)) sub' raw)

end TreeScan.Separate

end TimeTravelZF.Aux.Replay.Numeric.Internal
