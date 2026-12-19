import TimeTravelZF.BoundaryTISpecializeSeed
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Volume
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library (Site Reach paths descend follow followEq)
open TreeScan.Library.Encode (code val)
variable {n : Nat} {Δ : List (Formula n)} {x g l r : Term n} {R : Formula n}

variable (b : Book)
def start : Site := ⟨Aux.Replay.lower b.closed.proof [b.bad],0,0,[b.bad]⟩

theorem valid : (start b).Valid := Library.closedValid b.closed b.fits

def entries := paths (start b).tree

def location (e : List Bool) : Program 3 :=
  follow e (lowerCode.apply₁ (ClosedUse.constant
    (Source.Quote.addr b.closed.proof [b.bad])))

def address (e : List Bool) : Term n := Library.descend e (lowered (ClosedUse.raw b.closed))

def locationEq (e : List Bool) (ys : Fin 3 → Term n) :
    Proof Δ (.eq (.app (location b e) ys) (address b e)) :=
  followEq e (unaryComp lowerCode _ ys (ClosedUse.constEq _ ys))

def exactAddress {p : List Bool} {z : Site} (path : Reach (start b) p z) :
    Proof Δ (.eq (address b p) (code z)) :=
  Library.Encode.resolve p path (Library.Encode.commute b.closed.proof [b.bad])

def matchP (e : List Bool) := gate current (location b e) (constNat 3 1)
def lookup : List (List Bool) → Program 3
  | [] => .zero 3
  | e :: es => eitherP (matchP b e) (lookup es)

def hit (e : List Bool) (l r : Term n) (eq : Proof Δ (.eq x (address b e))) :
    Proof Δ (.eq (.ternary (matchP b e) x l r) .one) :=
  gateIntro (currentEq x l r) (locationEq b e (input x l r)) eq (oneEq _)

def intro (es : List (List Bool)) (e : List Bool) (l r : Term n) (mem : e ∈ es)
    (eq : Proof Δ (.eq x (address b e))) : Proof Δ (.eq (.ternary (lookup b es) x l r) .one) := by
  match es with
  | [] => exact False.elim (List.not_mem_nil mem)
  | a :: es =>
    refine (branchEq _ _ _ _ _).eqTrans ?_
    if same : e = a then
      subst a
      exact firstChoice _ (hit b e l r eq)
    else
      exact secondChoice _ (intro es e l r ((List.mem_cons.mp mem).resolve_left same) eq)
termination_by structural es

def elim {Δ : List (Formula n)} (es : List (List Bool)) (ok : Proof Δ (.eq (.ternary (lookup b es) x l r) .one))
    (step : ∀ e ∈ es, Proof Δ (.imp (.eq x (address b e)) R)) : Proof Δ R := by
  match es with
  | [] => exact .absurd (.impElim (.succNotZero .zero) (ok.symmEq.eqTrans (.equation (.zero _))))
  | e :: es =>
    refine chooseCases ((branchEq (matchP b e) (lookup b es) x l r).symmEq.eqTrans ok) ?_ ?_
    · refine .impIntro (.impElim (PRA.under _ (step e (List.mem_cons_self ..))) ?_)
      exact .conjLeft (gateElim (c := constNat 3 1) (currentEq x l r)
        (locationEq b e (input x l r)) assumeEq)
    · exact .impIntro (elim es assumeEq (fun a ha =>
        PRA.under _ (step a (List.mem_cons_of_mem e ha))))
termination_by structural es

end TimeTravelZF.Inaccessible.Induction.Transfer.Volume
