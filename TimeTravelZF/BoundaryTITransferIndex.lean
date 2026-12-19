import TimeTravelZF.BoundaryTITransferOperations
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Index
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library (Site Reach paths descend follow followEq)
open TreeScan.Library.Encode (code val)
variable {n : Nat} {Δ : List (Formula n)} {x g l r : Term n} {R : Formula n}

abbrev Idx := Fin transferBooks.length
abbrev Key := Idx × List Bool
def entry (j : Idx) := transferBooks.get j
def start (j : Idx) : Site :=
  ⟨Aux.Replay.lower (entry j).closed.proof [(entry j).bad],0,0,[(entry j).bad]⟩

theorem valid (j : Idx) : (start j).Valid := Library.closedValid (entry j).closed (entry j).fits

def entries : List Key :=
  (List.finRange transferBooks.length).flatMap fun j =>
    (paths (start j).tree).map (fun p => (j,p))

theorem listed (j : Idx) (p : List Bool) : (j,p) ∈ entries ↔ p ∈ paths (start j).tree := by
  simp [entries,List.mem_flatMap]

def location (e : Key) : Program 3 :=
  follow e.2 (lowerCode.apply₁ (ClosedUse.constant
    (Source.Quote.addr (entry e.1).closed.proof [(entry e.1).bad])))

def address (e : Key) : Term n := Library.descend e.2 (lowered (ClosedUse.raw (entry e.1).closed))

def locationEq (e : Key) (ys : Fin 3 → Term n) :
    Proof Δ (.eq (.app (location e) ys) (address e)) :=
  followEq e.2 (unaryComp lowerCode _ ys (ClosedUse.constEq _ ys))

def exactAddress {j : Idx} {p : List Bool} {z : Site} (path : Reach (start j) p z) :
    Proof Δ (.eq (address (j,p)) (code z)) :=
  Library.Encode.resolve p path (Library.Encode.commute (entry j).closed.proof [(entry j).bad])

def matchP (e : Key) := gate current (location e) (constNat 3 1)
def lookup : List Key → Program 3
  | [] => .zero 3
  | e :: es => eitherP (matchP e) (lookup es)

def hit (e : Key) (l r : Term n) (eq : Proof Δ (.eq x (address e))) :
    Proof Δ (.eq (.ternary (matchP e) x l r) .one) :=
  gateIntro (currentEq x l r) (locationEq e (input x l r)) eq (oneEq _)

def intro (es : List Key) (e : Key) (l r : Term n) (mem : e ∈ es)
    (eq : Proof Δ (.eq x (address e))) : Proof Δ (.eq (.ternary (lookup es) x l r) .one) := by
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

def elim {Δ : List (Formula n)} (es : List Key) (ok : Proof Δ (.eq (.ternary (lookup es) x l r) .one))
    (step : ∀ e ∈ es, Proof Δ (.imp (.eq x (address e)) R)) : Proof Δ R := by
  match es with
  | [] => exact .absurd (.impElim (.succNotZero .zero) (ok.symmEq.eqTrans (.equation (.zero _))))
  | e :: es =>
    refine chooseCases ((branchEq (matchP e) (lookup es) x l r).symmEq.eqTrans ok) ?_ ?_
    · refine .impIntro (.impElim (PRA.under _ (step e (List.mem_cons_self ..))) ?_)
      exact .conjLeft (gateElim (c := constNat 3 1) (currentEq x l r)
        (locationEq e (input x l r)) assumeEq)
    · exact .impIntro (elim es assumeEq (fun a ha =>
        PRA.under _ (step a (List.mem_cons_of_mem e ha))))
termination_by structural es

end TimeTravelZF.Inaccessible.Induction.Transfer.Index
