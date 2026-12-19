import TimeTravelZF.BoundaryTIVolumeReach
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Volume
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library (Site Reach paths descend follow followEq)
open TreeScan.Library.Encode (code val)
variable {n : Nat} {Δ : List (Formula n)} {x g l r : Term n} {R : Formula n}

variable (b : Book) {q scanner : Program 3}
def shared (q : Program 3) := rule b (Index.rule q)

def admit (ok : Proof Δ (provesAt q x g)) : Proof Δ (provesAt (shared b q) x g) :=
  promote b (Index.promote ok)

def selected (q : Program 3) (a : Book) (x g : Term n) :=
  Formula.conj (.eq x (ClosedUse.cell a.closed g))
    (.conj (present g (ClosedUse.form a.bad))
      (provesAt (shared b q) (lowered (ClosedUse.raw a.closed)) (push (ClosedUse.form a.bad) .zero)))

def select (q : Program 3) (h : Proof Δ (enabled (ClosedUse.rule b.closed) scanner x g)) :
    Proof Δ (selected b q b x g) := by
  have parsed := ClosedUse.elim b.closed h
  exact .conjIntro (.conjLeft parsed) (.conjIntro (.conjRight parsed) (atRoot b (Index.rule q)))

def selectOld (q : Program 3) (j : Index.Idx) (h : Proof Δ (Index.selected q j x g)) :
    Proof Δ (selected b q (Index.entry j) x g) :=
  .conjIntro (.conjLeft h) (.conjIntro (.conjLeft (.conjRight h))
    (promote b (.conjRight (.conjRight h))))

def fromSite (s : Site) (x g : Term n) :=
  Formula.conj (.eq x (code s)) (.eq (ctx x) g)

def allCases (ok : Proof Δ (provesAt (shared b q) x g))
    (normal : Proof Δ (.imp (provesAt q x g) R))
    (old : ∀ (j : Index.Idx) (p : List Bool) (z : Site), Reach (Index.start j) p z → z.Valid →
      Proof Δ (.imp (fromSite z x g) R))
    (newSite : ∀ (p : List Bool) (z : Site), Reach (start b) p z → z.Valid →
      Proof Δ (.imp (fromSite z x g) R)) :
    Proof Δ R := by
  refine dispatch b ok ?_ newSite
  exact .impIntro (Index.dispatch (.logical (.premise .zero)) (PRA.under _ normal)
    (fun j p z reach valid => PRA.under _ (old j p z reach valid)))

end TimeTravelZF.Inaccessible.Induction.Transfer.Volume
