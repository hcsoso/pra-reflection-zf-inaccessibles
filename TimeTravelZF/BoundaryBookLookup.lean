import TimeTravelZF.BoundaryCutDispatch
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

def start (k : Nat) : Site := ⟨interior k,0,0,pages k⟩

theorem valid (k : Nat) : (start k).Valid :=
  ⟨Aux.Replay.lower_normal _ _, checkedInterior k⟩

theorem read (h : bs ∈ paths (interior k)) :
    Reach (start k) bs (bs.foldl advance (start k)) ∧
    (bs.foldl advance (start k)).Valid := by
  obtain ⟨z,hz⟩ := Library.reachable h 0 0 (pages k)
  have step : Reach (start k) bs z := hz
  rw [step.read]
  exact ⟨step,step.valid (valid k)⟩

def point (k : Nat) (bs : List Bool) : Term n := Library.descend bs (bookRoot k)
def locate (k : Nat) (bs : List Bool) : Program 3 :=
  Library.follow bs (lowerCode.apply₁ (ClosedUse.constant (bookProgram k)))

def locateEq (k : Nat) (bs : List Bool) (ys : Fin 3 → Term n) :
    Proof Δ (.eq (.app (locate k bs) ys) (point k bs)) :=
  Library.followEq bs (unaryComp lowerCode _ ys (ClosedUse.constEq _ ys))

def atSite (path : Reach (start k) bs z) : Proof Δ (.eq (point k bs) (code z)) :=
  Library.Encode.resolve bs path (Library.Encode.commute (manuscript k).erase (pages k))

def matchP (k : Nat) (e : List Bool) := gate current (locate k e) (constNat 3 1)
def lookup (k : Nat) : List (List Bool) → Program 3
  | [] => .zero 3
  | e :: es => eitherP (matchP k e) (lookup k es)

def hit (e : List Bool) (l r : Term n) (eq : Proof Δ (.eq x (point k e))) :
    Proof Δ (.eq (.ternary (matchP k e) x l r) .one) :=
  gateIntro (currentEq x l r) (locateEq k e (input x l r)) eq (oneEq _)

def intro (es : List (List Bool)) (e : List Bool) (l r : Term n) (mem : e ∈ es)
    (eq : Proof Δ (.eq x (point k e))) : Proof Δ (.eq (.ternary (lookup k es) x l r) .one) := by
  match es with
  | [] => exact False.elim (List.not_mem_nil mem)
  | a :: es =>
    refine (branchEq _ _ _ _ _).eqTrans ?_
    if same : e = a then
      subst a
      exact firstChoice _ (hit e l r eq)
    else
      exact secondChoice _ (intro es e l r ((List.mem_cons.mp mem).resolve_left same) eq)
termination_by structural es

def elim {Δ : List (Formula n)} (es : List (List Bool)) (ok : Proof Δ (.eq (.ternary (lookup k es) x l r) .one))
    (step : ∀ e ∈ es, Proof Δ (.imp (.eq x (point k e)) R)) : Proof Δ R := by
  match es with
  | [] => exact .absurd (.impElim (.succNotZero .zero) (ok.symmEq.eqTrans (.equation (.zero _))))
  | e :: es =>
    refine chooseCases ((branchEq (matchP k e) (lookup k es) x l r).symmEq.eqTrans ok) ?_ ?_
    · refine .impIntro (.impElim (PRA.under _ (step e (List.mem_cons_self ..))) ?_)
      exact .conjLeft (gateElim (c := constNat 3 1) (currentEq x l r)
        (locateEq k e (input x l r)) assumeEq)
    · exact .impIntro (elim es assumeEq (fun a ha =>
        PRA.under _ (step a (List.mem_cons_of_mem e ha))))
termination_by structural es

end TowerReplay
end TimeTravelZF.Inaccessible.Theory.Compile
