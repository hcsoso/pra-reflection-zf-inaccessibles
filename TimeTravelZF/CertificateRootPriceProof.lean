import TimeTravelZF.CertificateRootSlot

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template.Root
open Program PRLogic PRA Scan Scan.MP Assembly Walk
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open RootCode (arguments advance root)
variable {n : Nat} {Δ : List (Formula n)} {x y i w d a b t : Term n}

open Inaccessible.Deduction.Permanent.Merge.Reserve
variable {Δ₂ : List (Formula 2)}
open History.Generate.Command

def unary (r : Action 2) (f : Term 2) {d x y : Term 2}
    (h : Proof Δ₂ (.eq (r.term d x) y)) :
    Proof Δ₂ (.eq (r.term d (Layout.applyOne f x)) (Layout.applyOne f y)) :=
  app r .one f ((r.link _ _ _).eqTrans (mapTwo .nodeCode h (r.empty _)))

def pair (k : Nat) (w x : Term 2) : Pattern.Slots 2 2 :=
  fun d => Fin.cases (Layout.priced k (root w x d))
    (Fin.cases (root w x d) Fin.elim0)

def pairOk (k : Nat) (w x : Term 2) : Standard.Admissible Δ₂ (pair k w x) w where
  valid d i := Fin.cases (Layout.pricedOk k (RootCode.rootOk w x d))
    (Fin.cases (RootCode.rootOk w x d) (fun j => Fin.elim0 j)) i
  stable := by
    constructor
    · intro d j h i
      have p := rootShift (Δ := Δ₂) w x d j h
      exact Fin.cases (unary .shift (Layout.symbol k) p)
        (Fin.cases p (fun j => Fin.elim0 j)) i
    · intro d j h i t
      have p := rootSubst (Δ := Δ₂) w x d j h t
      exact Fin.cases (unary (.inst t) (Layout.symbol k) p)
        (Fin.cases p (fun j => Fin.elim0 j)) i

def headerPrice (k : Nat) : Term 2 :=
  (History.header (Launch.root k (.var 0) (.var 1))).budget

def price (k : Nat) (x : Term 2) {w : Term 2} (G : Ambient Δ₂ w) :
    Row Δ₂ w (G.tail 0) (equals (Pattern.expr (pair k w x 0) (headerPrice k))
      (successorCode (Layout.amount k (root w x 0)))) := by
  have h : Proof [] (.eq (headerPrice k) (Launch.limit (.var 0))) :=
    (Launch.readRoot k (.var 0) (.var 1)).budget
  exact Standard.reuse (pairOk k w x) G h

end TimeTravelZF.Arithmetic.Certificate.Template.Root
