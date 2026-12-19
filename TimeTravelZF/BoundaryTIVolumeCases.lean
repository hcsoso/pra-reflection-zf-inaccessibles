import TimeTravelZF.BoundaryTIVolumeShared
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Volume
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library (Site Reach paths descend follow followEq)
open TreeScan.Library.Encode (code val)
variable {n : Nat} {Δ : List (Formula n)} {x g l r : Term n} {R : Formula n}

variable {scanner q a b : Program 3} {A : Signed.Formula} {m : Nat}

def branch (ha : Proof Δ (.imp (enabled a scanner x g) R))
    (hb : Proof Δ (.imp (enabled b scanner x g) R)) :
    Proof Δ (.imp (enabled (eitherP a b) scanner x g) R) :=
  .impIntro (TreeScan.alternative (.logical (.premise .zero)) (PRA.under _ ha) (PRA.under _ hb))

def menuCases (l : Nat) (base : Proof Δ (.imp (enabled q scanner x g) R))
    (step : ∀ j < l, Proof Δ (.imp (Specialize.accepts A m j x g) R)) :
    Proof Δ (.imp (enabled (Specialize.menu A m q l) scanner x g) R) := by
  match l with
  | 0 => exact base
  | l+1 =>
    refine branch ?_ (menuCases l base (fun j hj => step j (Nat.lt_succ_of_lt hj)))
    exact .impIntro (.impElim (PRA.under _ (step l (Nat.lt_succ_self _)))
      (Specialize.inspect A (.logical (.premise .zero))))
termination_by structural l

def oldCase (k : Nat)
    (base : Proof Δ (.imp (provesAt (Theory.Compile.TowerReplay.rules k.pred) x g) R)) :
    Proof Δ (.imp (enabled (Specialize.legacy k) scanner x g) R) := by
  refine .impIntro (.impElim (PRA.under _ base) ?_)
  have h : Proof (enabled (Specialize.legacy k) scanner x g :: Δ)
      (enabled (Specialize.legacy k) scanner x g) := .logical (.premise .zero)
  exact enter ((Theory.Compile.TowerReplay.reuseEq _ _ _ _).symmEq.eqTrans (.conjRight h))
    (.conjLeft h)

structure CasesFor (Δ : List (Formula n)) (scanner q : Program 3) (k : Nat)
    (A : Signed.Formula) {m : Nat} (ok : A.arity ≤ m) (x g : Term n) (R : Formula n) where
  source : Proof Δ (.imp (provesAt (Theory.Compile.TowerReplay.rules k.pred) x g) R)
  keepOne : Proof Δ (.imp (enabled (Keep.rule 1) scanner x g) R)
  keepTwo : Proof Δ (.imp (enabled (Keep.rule 2) scanner x g) R)
  unpack : Proof Δ (.imp (enabled unpackRule scanner x g) R)
  witness : Proof Δ (.imp (enabled witnessRule scanner x g) R)
  clash : Proof Δ (.imp (enabled clashRule scanner x g) R)
  cut : Proof Δ (.imp (enabled cutRule scanner x g) R)
  split : Proof Δ (.imp (enabled splitRule scanner x g) R)
  inst : Proof Δ (.imp (enabled Inst.rule scanner x g) R)
  successor : Proof Δ (.imp (Literal.accepts Literal.successorBody x g) R)
  number : ∀ j < m, Proof Δ (.imp (Specialize.accepts A m j x g) R)
  matrix : Proof Δ (.imp (selected (Matrix.book A ok) q (Matrix.book A ok) x g) R)
  fixed : ∀ j : Index.Idx, Proof Δ (.imp (selected (Matrix.book A ok) q (Index.entry j) x g) R)

def scannerFor (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :=
  Reader.scanner (Specialize.table (Specialize.extra k) A ok)

def route (k : Nat) (ok : A.arity ≤ m)
    (h : Proof Δ (provesAt (scannerFor k A ok) x g))
    (c : CasesFor Δ (scannerFor k A ok) q k A ok x g R) :
    Proof Δ R := by
  refine Index.route q h ?_ ?_
  · refine branch ?_ (branch c.inst (branch c.split (branch c.cut (branch c.clash
      (branch c.witness (branch c.unpack (branch c.keepTwo (branch ?_
        (menuCases m (branch c.keepOne (oldCase k c.source)) c.number)))))))))
    · exact .impIntro (.impElim (PRA.under _ c.successor)
        (Literal.inspect Literal.successorBody (.logical (.premise .zero))))
    · exact .impIntro (.impElim (PRA.under _ c.matrix)
        (select _ q (.logical (.premise .zero))))
  · intro j
    exact .impIntro (.impElim (PRA.under _ (c.fixed j))
      (selectOld _ q j (.logical (.premise .zero))))

end TimeTravelZF.Inaccessible.Induction.Transfer.Volume
