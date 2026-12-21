import TimeTravelZF.CertificateReplyNumber
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.NumericBridge
open Arithmetic Arithmetic.Program PRLogic PRA Aux
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan Library Library.Encode Source.Quote
open TreeScan.Travel.Agreement.ProofTree.Depth
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}
  {xs : List (Term n)} {σ : Nat → Num} {d : Nat} {D : Signed.Atom}
open TreeScan.Travel TreeScan.Travel.Agreement Script.Scan Lowering
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
variable {N p s log f g c u a b : Term n} {A B : Signed.Formula}
open Inputs.Archive Inputs.Archive.Links
open Inputs ProofTree
open Cert (header)
open Track.Batch (baseAt testAt)
variable {z : Term n} {i : Nat}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open Ledger
variable {k : Nat} {tab board bound labels : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply (snapshot)
namespace Tower
variable {G : Site n} {T : Signed.Formula}
open Deduction.Permanent
open Track.Batch (noteAt refAt images)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth
open Aux.Replay (sourceGrade)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Service.Least
open TreeScan.Travel.Grid
open Merge.Reserve.History.Generate.Command

namespace Runtime
variable {r : Slot n} {v j : Term n}

def checked (G : Site n) (labels log w f : Term n) (o : Output n) :=
  certified G.level G.budget G.table G.pages G.board (snapshot G.level G.pages G.board)
    log (size log) labels w f o

def leaf (w f x z : Term n) : Output n := ⟨x,node (header f x w z) .zero .zero⟩
def both (w f g : Term n) (a b : Output n) : Output n :=
  let x := evidencePair a.value b.value
  ⟨x,node (header (joinCode 9 f g) x w .zero) a.tree b.tree⟩
def pack (w f t : Term n) (a : Output n) : Output n :=
  let x := tagTerm 4 (Travel.pair t a.value)
  ⟨x,node (header (tagTerm 11 f) x w .zero) a.tree .zero⟩

def atom {q : Nat} (lo : 5 < q) (hi : q < 8) (h : Proof Δ (Truth.holds w (tagTerm q f))) :
    Proof Δ (checked G labels log w (tagTerm q f) (leaf w (tagTerm q f) .zero .zero)) :=
  .conjIntro (towerLeaf (j := q) (by omega) (Nested.positive (by omega)))
    (.conjIntro (safeLeaf lo (by omega)) (Deep.leaf (by omega) (Truth.ofAtom (by omega) (.refl _) h)))

def negative (free : Proof Δ (clean G f r.images w)) (live : Proof Δ (r.saved G log v w f)) :
    Proof Δ (checked G labels log w (tagTerm 8 f) (leaf w (tagTerm 8 f) r.value r.pointer)) :=
  .conjIntro (towerLeaf (j := 8) (by decide) (useSaved free live))
    (.conjIntro (safeLeaf (j := 8) (by decide) (by decide))
      (Deep.leaf (q := 8) (by decide) (Truth.denial _ _ _)))

def combine {l m : Output n} (p : Proof Δ (checked G labels log w f l))
    (q : Proof Δ (checked G labels log w g m)) :
    Proof Δ (checked G labels log w (joinCode 9 f g) (both w f g l m)) :=
  .conjIntro (Nested.combine .zero p.conjLeft q.conjLeft)
    (.conjIntro (safePair p.conjRight.conjLeft q.conjRight.conjLeft)
      (Deep.combine p.conjRight.conjRight q.conjRight.conjRight))

def number {l : Output n} (t : Term n) (p : Proof Δ (checked G labels log (Env.extended true w t) f l)) :
    Proof Δ (checked G labels log w (tagTerm 11 f) (pack w f t l)) :=
  .conjIntro (Nested.packNumber .zero .zero p.conjLeft)
    (.conjIntro (safeNumber p.conjRight.conjLeft) (numberDeep t p.conjLeft p.conjRight.conjRight))

end Runtime
end Tower
end TimeTravelZF.Inaccessible.Induction.NumericBridge