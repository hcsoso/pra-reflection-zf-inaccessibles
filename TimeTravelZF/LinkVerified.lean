import TimeTravelZF.BookRoots

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

def subsetBridge (d : Nat) (inc : Proof Δ (Keep.included ctx d h)) : Proof Δ (Travel.sub h ctx) := by
  induction d generalizing h with
  | zero => exact (mapTwo Lists.included inc (.refl ctx)).eqTrans (subNil ctx)
  | succ d ih =>
    have e := Proof.conjLeft inc
    have rest := Proof.conjRight inc
    exact (mapTwo Lists.included e (.refl ctx)).eqTrans
      (subCons (memberBridge (.conjLeft rest)) (ih (.conjRight rest)))

structure Verified (Δ : List (Formula n)) (driver : Program 4)
    (p i g s x ctx pc w xs a book log refs : Term n) where
  run : Tracked Δ driver p i g s x ctx pc w xs a book log refs
  sites : Proof Δ (Sites.valid Library.rule log)
  tree : Proof Δ (provesAt Library.rule x ctx)

variable {driver : Program 4}

def Verified.start (driver : Program 4) (p : Term n) (ok : Proof Δ (.eq (.unary refuteZF p) .one)) :
    let N := (source driver).budget p
    Verified Δ driver p .zero .zero (Anchor.initial N) (Reindex.root p) .zero
      .zero Reindex.emptyFrame .zero .zero .zero .zero .zero :=
  ⟨Links.start driver p,Entries.nil _ _,Library.promote (Replace.refutation p ok)⟩

def Verified.right (old : Verified Δ driver p i g s (cutCell f ctx l r) ctx pc w xs a book log refs)
    (en : Proof Δ (enabled cutRule Replace.scanner (cutCell f ctx l r) ctx)) :
    let N := (source driver).budget p
    Verified Δ driver p (.unary .succ i) (Exit.moves s g) (Exit.dst N s g) r (push (neg f) ctx)
      (.binary skipLeft pc l) w (Exit.saved N s g (Exit.branch pc w) xs)
      (push (token N s g pc w xs l) a) (Ledger.insert N s g ctx xs a book)
      (add N s g f ctx pc w xs l a refs log) (push (ref (size log) f ctx a refs) refs) :=
by
  have e := childrenChecked en
  exact ⟨old.run.right,Sites.store _ _ _ _ _ _ _ _ old.sites (Library.promote (.conjLeft e)),Library.promote (.conjRight e)⟩

def Verified.keep (old : Verified Δ driver p i g s (unaryCell 1 h ctx l) ctx pc w xs a book log refs)
    {d : Nat} (en : Proof Δ (enabled (Keep.rule d) Replace.scanner (unaryCell 1 h ctx l) ctx)) :
    let N := (source driver).budget p
    Verified Δ driver p (.unary .succ i) (moveList g s) (board N g s) l h pc w
      (Reindex.subset ctx h xs) (Reindex.subset ctx h a) book log (Reindex.subset ctx h refs) :=
by
  have e := Proof.conjRight (Keep.elim en)
  have argEq := cellArgument (Δ := Δ) .one 1 h ctx l .zero
  have el := cellLeft (Δ := Δ) .one (tagTerm 1 h) ctx l .zero
  exact ⟨old.run.keep (subsetBridge d (Keep.move d argEq (.conjLeft e))),old.sites,
    Library.promote ((mapTwo (checkAt Replace.scanner) el.symmEq argEq.symmEq).eqTrans (.conjRight e))⟩

def Verified.clash (old : Verified Δ driver p i g s (clashAddr f ctx) ctx pc w xs a book log refs)
    (en : Proof Δ (enabled clashRule Replace.scanner (clashAddr f ctx) ctx)) :
    let t := pick ctx a (neg f)
    let r := pick ctx refs (neg f)
    let y := keyDot t
    let z := markDot t
    let j := origin t
    Verified Δ driver p (.unary .succ i) (push (Travel.move y z y z j) g)
      (result s (keyData t) (markData t) (Annotation.page t) (Annotation.pivot t) j z)
      (Annotation.left t) (push (sourceF r) (context r)) (.unary .succ (counter t))
      (Exit.branch (counter t) (Annotation.frame t)) (shifted (pick ctx xs f) j (Annotation.deps t))
      (push (moved (keyData t) (Annotation.page t) (pick ctx a f)) (notes r)) book log
      (push (pick ctx refs f) (children r)) := by
  have e := both en
  exact ⟨old.run.clash (.conjLeft e) (.conjRight e),old.sites,
    Sites.fetch old.sites (choose old.run.active (.conjLeft e))⟩

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
