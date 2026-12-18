import TimeTravelZF.BoundaryBookLookup
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Theory.Compile
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script Script.Scan TreeScan
open TreeScan.Travel.Agreement Lowering
variable {n : Nat} {Δ : List (Formula n)} {p a g t b x y l r : Term n}

namespace TowerReplay
open TreeScan.Library (Site Reach paths descend advance)
open TreeScan.Library.Encode (code val)
variable {k : Nat} {s z : Site} {bs : List Bool} {R : Formula n}

/-- Package the top-level cuts, the old library and reachable tower
instructions as three separate sources of replay evidence. -/
def reuse (rule : Program 3) := (scan rule).apply₁ (.proj 0 : Program 3)
def rules (k : Nat) := eitherP (reuse (scanRules k))
  (eitherP (reuse Library.rule) (lookup k (paths (interior k))))

def reuseEq (q : Program 3) (x l r : Term n) :
    Proof Δ (.eq (.ternary (reuse q) x l r) (.unary (scan q) x)) :=
  unaryComp _ _ (input x l r) (currentEq x l r)

def promote {q : Program 3} (path : Includes (reuse q) (rules k))
    (ok : Proof Δ (provesAt q x g)) : Proof Δ (provesAt (rules k) x g) := by
  have parts := recover ok
  have src := Proof.conjRight parts
  exact enter ((atLive _ (liveOf src)).eqTrans
    (path.apply ((reuseEq q _ _ _).eqTrans src))) (.conjLeft parts)

def fromCut (ok : Proof Δ (checked k x g)) : Proof Δ (provesAt (rules k) x g) :=
  promote (q := scanRules k) (.first .here) (.conjLeft ok)

def fromLibrary (k : Nat) (ok : Proof Δ (provesAt Library.rule x g)) :
    Proof Δ (provesAt (rules k) x g) :=
  promote (.second (.first .here)) ok

def accept (path : Reach (start k) bs z) :
    Proof Δ (provesAt (rules k) (code z) (val (Source.Quote.contextP z.gamma))) := by
  have p : Includes (lookup k (paths (interior k))) (rules k) := .second (.second .here)
  exact enter ((atLive _ (Library.Encode.liveRaw _ _)).eqTrans
    (p.apply (intro _ bs _ _ path.mem (atSite path).symmEq))) (Stock.addressContext _ _ _ _)

def child {side : Bool} (path : Reach (start k) bs s) (edge : Reach s [side] z)
    (eq : Proof Δ (.eq x (Library.Encode.select side (code s)))) :
    Proof Δ (provesAt (rules k) x (val (Source.Quote.contextP z.gamma))) := by
  have next := path.append edge
  have e : Proof Δ (.eq (point k (bs ++ [side])) x) := by
    unfold point
    rw [Library.descendAppend]
    cases side
    · exact (mapOne .leftCode (mapOne .rightCode (mapOne .pred (atSite path)))).eqTrans eq.symmEq
    · exact (mapOne .rightCode (mapOne .rightCode (mapOne .pred (atSite path)))).eqTrans eq.symmEq
  exact transport (e.symmEq.eqTrans (atSite next)) (.refl _) (accept next)

def Cases (k : Nat) (Δ : List (Formula n)) (x g : Term n) (R : Formula n) :=
  ∀ (bs : List Bool) (z : Site), Reach (start k) bs z → z.Valid →
    Proof Δ (.imp (.conj (.eq x (code z)) (.eq g (val (Source.Quote.contextP z.gamma)))) R)

def pointCase (path : Reach (start k) bs z) (e : Proof Δ (.eq x (point k bs)))
    (same : Proof Δ (.eq (ctx x) g)) :
    Proof Δ (.conj (.eq x (code z)) (.eq g (val (Source.Quote.contextP z.gamma)))) := by
  have h := e.eqTrans (atSite path)
  exact .conjIntro h (same.symmEq.eqTrans ((ctxMap h).eqTrans (Stock.addressContext _ _ _ _)))

def casesAt (ok : Proof Δ (provesAt (rules k) x g))
    (top : Proof Δ (.imp (provesAt (scanRules k) x g) R))
    (old : Proof Δ (.imp (provesAt Library.rule x g) R))
    (steps : Cases k Δ x g R) : Proof Δ R := by
  have parts := recover ok
  refine branchCases (a := reuse (scanRules k))
    (b := eitherP (reuse Library.rule) (lookup k (paths (interior k))))
    (x := x) (.conjRight parts) ?_ ?_
  · exact .impIntro (.impElim (PRA.under _ top) (enter
      ((reuseEq _ _ _ _).symmEq.eqTrans assumeEq) (PRA.under _ (.conjLeft parts))))
  apply Proof.impIntro
  let l := Term.unary (scan (rules k)) (lhs x)
  let r := Term.unary (scan (rules k)) (rhs x)
  refine chooseCases ((branchEq (reuse Library.rule) (lookup k (paths (interior k))) x l r).symmEq.eqTrans
    assumeEq) ?_ ?_
  · exact .impIntro (.impElim (PRA.under _ (PRA.under _ old)) (enter
      ((reuseEq _ _ _ _).symmEq.eqTrans assumeEq) (PRA.under _ (PRA.under _ (.conjLeft parts)))))
  refine .impIntro (elim (x := x) (l := l) (r := r) (k := k) _ assumeEq ?_)
  intro p mem
  have h := read mem
  have use := steps p _ h.1 h.2
  have same := Proof.conjLeft parts
  refine .impIntro (.impElim (PRA.under _ (PRA.under _ (PRA.under _ use))) ?_)
  exact pointCase h.1 assumeEq (PRA.under _ (PRA.under _ (PRA.under _ same)))

end TowerReplay
end TimeTravelZF.Inaccessible.Theory.Compile
