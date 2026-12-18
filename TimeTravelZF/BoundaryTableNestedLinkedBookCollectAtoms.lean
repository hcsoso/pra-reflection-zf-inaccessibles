import TimeTravelZF.BoundaryTableNestedLinkedBookCollectEvidence
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Launch
variable {driver : Program 3}

namespace BankSeed
variable {X W I U V : Term n}

namespace Numerals
variable {M : Term n}

namespace Batch
variable {P Q : Term n}

namespace Supply
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open Source.Quote (num)
variable {pc xs : Term n} {idx depth nums : Nat} {term : Aux.Num} {Γ : Aux.Ctx}
variable {PC EnvCode Values fallback : Program 3}

namespace Physical
open ChoiceBatch (Link linked)
variable {log ctx cs key mark pivot tick₁ tick₂ credit hist₁ hist₂ : Term n}

open Travel.Agreement.ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (noteAt refAt)
variable {receiver : Term n}


namespace Opening
namespace Birth
open Cert.Vault.Special
open Prefix.Check (entries)
variable {ar past : Term n}

namespace OrdinaryCall
variable {table frame deps ann kids : Term n}

open Annotation (keyDot markDot keyData markData counter)
open Travel.Funding (required depth demand)

namespace TableCopy

namespace Nested
open Track.Batch (baseAt packet images)
open Annotation (consEq)
variable {bound v₀ : Term n}

open Track.Batch (Directed)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (riseSaved)
variable {dst : Term n}

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (carryAgreement)
open Copy
namespace Right
open ObjectWalk ObjectWalk.Joint
open Travel.Agreement.Occurrence
variable {ar : Term n}

open Lowering
open ProofTree.Move (form proofAt)
open ProofTree.Context (owner)
open Cert (header pointer details)
open ProofTree.Path (pick gap useLeft useRight)

namespace Atoms
open Prefix.Check (paged)
open Ledger.Facts (pt)
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

def point (k : Nat) (v : Term n) (live : Proof Δ (Inputs.inRange (Env.obj y) i)) :
    Proof Δ (.eq (Merge.image k v (pt y i)) (pt (moved k v y) i)) :=
  (Copy.slotEq k v (.refl _) live).eqTrans
    (mapTwo getDefault (Proof.conjLeft (projections k v y)).symmEq (.refl i))

def both (k : Nat) (v : Term n) {idx : Nat} (lo : idx ≤ 2)
    (scope : Proof Δ (Joint.inScope f g (Env.obj y) m))
    (tag : Proof Δ (.eq (hd f) (.numeral idx))) :
    Proof Δ (.conj (.eq (Merge.image k v (pt y (lhs f))) (pt (moved k v y) (lhs f)))
      (.eq (Merge.image k v (pt y (rhs f))) (pt (moved k v y) (rhs f)))) := by
  have pts := Ledger.Facts.pairPoints lo scope tag
  exact .conjIntro (point k v (Joint.present (.conjLeft (Joint.forced (.conjLeft pts)))))
    (point k v (Joint.present (.conjLeft (Joint.forced (.conjRight pts)))))

def carried (v q : Term n) (eq : Proof Δ (.eq (Merge.image k v i) j))
    (old : Proof Δ (Ledger.Facts.live (paged ar k b) i)) :
    Proof Δ (.conj (Ledger.Facts.live (Paste.state k ar v b q) j)
      (Ledger.related (paged ar k b) i (Paste.state k ar v b q) j)) := by
  have pos := replaceBound (Prefix.Check.countEq ar k b) (.refl _) old
  exact .conjIntro (replaceBound (.refl _) (mapOne .succ eq) (Prefix.Check.live ar (Reserve.moved v q pos)))
    (Ledger.transitive (Paste.Evidence.same ar v q pos) (Ledger.reflex _ eq))

def shift1 (k : Nat) (v x z a d : Term n) (tag : Proof Δ (.eq (hd f) (.numeral 1))) :
    Proof Δ (.eq (copiedValue k v f x z a d) (.binary sendCode x (Merge.count v))) :=
  (Path.no (Path.miss (j := 8) tag (by decide)) _ _).eqTrans
    ((Path.no (Path.miss (j := 9) tag (by decide)) _ _).eqTrans
    ((Path.no (Path.miss (j := 10) tag (by decide)) _ _).eqTrans
    ((Path.no (Path.miss (j := 11) tag (by decide)) _ _).eqTrans (Path.yes tag _ _))))

def shift5 (k : Nat) (v x z a d : Term n) (tag : Proof Δ (.eq (hd f) (.numeral 5))) :
    Proof Δ (.eq (copiedValue k v f x z a d) (.binary sendCode x (Merge.count v))) :=
  (Path.no (Path.miss (j := 8) tag (by decide)) _ _).eqTrans
    ((Path.no (Path.miss (j := 9) tag (by decide)) _ _).eqTrans
    ((Path.no (Path.miss (j := 10) tag (by decide)) _ _).eqTrans
    ((Path.no (Path.miss (j := 11) tag (by decide)) _ _).eqTrans
    ((Path.no (Path.miss (j := 1) tag (by decide)) _ _).eqTrans (Path.yes tag _ _)))))

def facts (v q z a d : Term n) (scope : Proof Δ (Joint.inScope f g (Env.obj y) m))
    (old : Proof Δ (Ledger.Facts.entry L (paged ar k b) y f x)) :
    Proof Δ (Ledger.Facts.entry L (Paste.state k ar v b q) (moved k v y) f
      (copiedValue k v f x z a d)) := by
  have prior := Proof.conjRight old
  refine .conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_)
    (.conjIntro (.impIntro ?_) (.impIntro ?_))))
  · let P := Formula.eq (hd f) (.numeral 0)
    have h := Proof.impElim (PRA.under P (Proof.conjLeft old)) assumeEq
    have pts := both k v (idx := 0) (by decide) (PRA.under P scope) assumeEq
    have lft := carried v q (Proof.conjLeft pts) (.conjLeft h)
    have rgt := carried v q (Proof.conjRight pts) (.conjLeft (.conjRight h))
    exact Ledger.Facts.transportEq (.conjRight lft) (.conjRight rgt) (.conjLeft lft) (.conjLeft rgt) h
  · let P := Formula.eq (hd f) (.numeral 1)
    have h := Proof.impElim (PRA.under P (Proof.conjLeft prior)) assumeEq
    have pts := both k v (idx := 1) (by decide) (PRA.under P scope) assumeEq
    have pos := replaceBound (Prefix.Check.countEq ar k b) (.refl _) (Proof.conjLeft h)
    exact .conjIntro (.conjLeft (carried v q (Proof.conjRight pts) (.conjLeft h)))
      (Ledger.Facts.changeMember (.conjLeft pts) (.conjRight pts)
        (Ledger.Member.rewrite (shift1 k v x z a d (f := f) assumeEq).symmEq
          (Paste.Evidence.member v q pos (.conjRight h))))
  · let P := Formula.eq (hd f) (.numeral 3)
    have h := Proof.impElim (PRA.under P (Proof.conjLeft (Proof.conjRight prior))) assumeEq
    have pnt := Ledger.Facts.single (m := 3) (by decide) (by decide) (PRA.under P scope) assumeEq
    have eq := point k v (Joint.present (Proof.conjLeft (Joint.forced pnt)))
    have rel := carried v q eq (.conjLeft h)
    exact .conjIntro (.conjLeft rel) ((Proof.conjLeft (Proof.conjRight rel)).symmEq.eqTrans (.conjRight h))
  · let P := Formula.eq (hd f) (.numeral 4)
    have h := Proof.impElim (PRA.under P (Proof.conjLeft (Proof.conjRight (Proof.conjRight prior)))) assumeEq
    have pnt := Ledger.Facts.single (m := 4) (by decide) (by decide) (PRA.under P scope) assumeEq
    have eq := point k v (Joint.present (Proof.conjLeft (Joint.forced pnt)))
    have rel := carried v q eq (.conjLeft h)
    exact .conjIntro (.conjLeft rel) (Ledger.moveTag (.conjRight rel) (.conjRight h))
  · let P := Formula.eq (hd f) (.numeral 5)
    have h := Proof.impElim (PRA.under P (Proof.conjRight (Proof.conjRight (Proof.conjRight prior)))) assumeEq
    have pnt := Ledger.Facts.rowPoint (PRA.under P scope) assumeEq
    have eq := point k v (Joint.present (Proof.conjLeft (Joint.forced pnt)))
    exact Ledger.Subject.change eq (shift5 k v x z a d (f := f) assumeEq).symmEq
      (Ledger.tailEqOf (Ledger.tailEqOf (mapTwo (TreeScan.Library.Partial.Walk.run true)
        (.refl f) (Proof.conjRight (projections k v y)).symmEq))) (Paste.Evidence.subject v q h)


def same (v a d pivot h z : Term n) (old : Proof Δ (boundedSame (paged ar k b) i j)) :
    Proof Δ (boundedSame (Paste.state k ar v b (Travel.fields a d pivot h z))
      (Merge.image k v i) (Merge.image k v j)) := by
  let q := Travel.fields a d pivot h z
  have len := Prefix.Check.countEq (Δ := Δ) ar k b
  have hx := replaceBound len (.refl _) (Proof.conjLeft old)
  have hy := replaceBound len (.refl _) (Proof.conjLeft (Proof.conjRight old))
  have hit := changeMem (mapOne .leftCode (Prefix.Check.graphEq ar k b).symmEq)
    (Proof.conjRight (Proof.conjRight old))
  have land := Regularity.landed (Δ := Δ) (k := k) (u := v) (b := b) (q := q) (.refl _)
  exact .conjIntro (Prefix.Check.live ar (Reserve.moved v q hx))
    (.conjIntro (Prefix.Check.live ar (Reserve.moved v q hy))
      (changeMem (mapOne .leftCode (Prefix.Check.graphEq ar _ _)) (land.copySame hx hy hit)))

def physical (v a d pivot h z : Term n) (scope : Proof Δ (Joint.inScope f g (Env.obj y) m))
    (old : Proof Δ (Ledger.Physical.atFrame (paged ar k b) y f)) :
    Proof Δ (Ledger.Physical.atFrame (Paste.state k ar v b (Travel.fields a d pivot h z))
      (moved k v y) f) := by
  have im := Ledger.Physical.liftEntry (dst := Paste.state k ar v b (Travel.fields a d pivot h z))
    (x := Merge.image k v (pt y (lhs f))) (y := Merge.image k v (pt y (rhs f)))
    (fun p => same v a d pivot h z p) (fun p => Paste.copyEdge v _ p) old
  refine .conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_))
  · let P := Formula.eq (hd f) (.numeral 0)
    have pts := both k v (idx := 0) (by decide) (PRA.under P scope) assumeEq
    have dst := Ledger.Physical.reindex (Proof.conjLeft pts) (Proof.conjRight pts) (PRA.under P im)
    exact .impElim (.conjLeft dst) assumeEq
  · let P := Formula.eq (hd f) (.numeral 1)
    have pts := both k v (idx := 1) (by decide) (PRA.under P scope) assumeEq
    have dst := Ledger.Physical.reindex (Proof.conjLeft pts) (Proof.conjRight pts) (PRA.under P im)
    exact .impElim (.conjLeft (.conjRight dst)) assumeEq
  · let P := Formula.eq (hd f) (.numeral 2)
    have pts := both k v (idx := 2) (by decide) (PRA.under P scope) assumeEq
    have dst := Ledger.Physical.reindex (Proof.conjLeft pts) (Proof.conjRight pts) (PRA.under P im)
    exact .impElim (.conjRight (.conjRight dst)) assumeEq

end Atoms
end Right
namespace Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection
open Right

def atomLaw (k : Nat) (ar L b y f g m x v a d pivot h z c i j : Term n) :=
  let dst := Paste.state k ar v b (Travel.fields a d pivot h z)
  Formula.imp (ObjectWalk.Joint.inScope f g (Env.obj y) m)
    (.imp (Ledger.Facts.entry L (Prefix.Check.paged ar k b) y f x)
      (.imp (Ledger.Physical.atFrame (Prefix.Check.paged ar k b) y f)
        (.conj (Ledger.Facts.entry L dst (Right.moved k v y) f (copiedValue k v f x c i j))
          (Ledger.Physical.atFrame dst (Right.moved k v y) f))))

def atomProof (k : Nat) (ar L b y f g m x v a d pivot h z c i j : Term n) :
    Proof Δ (atomLaw k ar L b y f g m x v a d pivot h z c i j) := by
  refine .impIntro (.impIntro (.impIntro (.conjIntro ?_ ?_)))
  · exact Atoms.facts v (Travel.fields a d pivot h z) c i j (g := g) (m := m)
      (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero)))
  · exact Atoms.physical v a d pivot h z (g := g) (m := m)
      (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise .zero))

def atomInPRA (k : Nat) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (atomLaw k (.var 16) (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact atomProof k _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection

end Nested

end TableCopy
end OrdinaryCall
end Birth
end Opening
end Physical
end Supply
end Batch
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
