import TimeTravelZF.CertificateReplyFuture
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

open PRA.Specialize
open Provenance (subRise)
variable {m : Nat} {h t : Term n}


def stable (G : Site n) (labels log w f : Term n) (a : Output n) :=
  Formula.conj (future G.level G.budget G.table G.pages G.board log w f a.value a.tree)
    (.conj (guarded labels (snapshot G.level G.pages G.board) a.tree) (Deep.ok a.tree))

def atLog {o : Output n} (p : Proof Δ (stable G labels log w f o))
    (e : Proof Δ (extendsLog log h)) : Proof Δ (checked G labels h w f o) :=
  .conjIntro (realize p.conjLeft e) p.conjRight

def move {o : Output n} (p : Proof Δ (stable G labels log w f o))
    (e : Proof Δ (extendsLog log h)) : Proof Δ (stable G labels h w f o) :=
  .conjIntro (advance p.conjLeft e) p.conjRight

theorem renameNum (i : Nat) : (Term.numeral (n := n) i).rename Fin.succ = Term.numeral i := by
  induction i with
  | zero => exact Term.rename_zero _
  | succ i ih => exact (Term.rename_unary _ .succ _).trans (congrArg (Term.unary .succ) ih)

def stableAtom {q : Nat} (lo : 5 < q) (hi : q < 8) (h : Proof Δ (Truth.holds w (tagTerm q f))) :
    Proof Δ (stable G labels log w (tagTerm q f) (leaf w (tagTerm q f) .zero .zero)) := by
  refine .conjIntro (.allIntro (.impIntro ?_))
    (atom (G := G) (labels := labels) (log := log) lo hi h).conjRight
  simp only [leaf,node,header,tagTerm,Travel.pair,rise,Term.rename_binary,Term.rename_zero,renameNum]
  exact towerLeaf (j := q) (by omega) (Nested.positive (by omega))

def stablePair {l m : Output n} (p : Proof Δ (stable G labels log w f l))
    (e : Proof Δ (extendsLog log h)) (q : Proof Δ (stable G labels h w g m)) :
    Proof Δ (stable G labels h w (joinCode 9 f g) (both w f g l m)) := by
  let left := move p e
  refine .conjIntro (.allIntro (.impIntro ?_))
    (combine (atLog p e) (atLog q (identity h))).conjRight
  have ext : Proof (extendsLog (rise h) (.var 0) :: Δ.map Formula.weaken)
      (extendsLog (rise h) (.var 0)) := .logical (.premise .zero)
  have l' := realize (PRA.under _ (liftTree left.conjLeft)) ext
  have m' := realize (PRA.under _ (liftTree q.conjLeft)) ext
  simp only [both,node,header,evidencePair,joinCode,tagTerm,Travel.pair,rise,
    Term.rename_binary,Term.rename_zero,renameNum]
  exact Nested.combine .zero l' m'

def stableNumber {l : Output n} (t : Term n)
    (p : Proof Δ (stable G labels log (Env.extended true w t) f l)) :
    Proof Δ (stable G labels log w (tagTerm 11 f) (pack w f t l)) := by
  refine .conjIntro (.allIntro (.impIntro ?_))
    (number t (atLog p (identity log))).conjRight
  have ext : Proof (extendsLog (rise log) (.var 0) :: Δ.map Formula.weaken)
      (extendsLog (rise log) (.var 0)) := .logical (.premise .zero)
  have body := realize (PRA.under _ (liftTree p.conjLeft)) ext
  simp only [pack,node,header,tagTerm,Travel.pair,rise,Env.extended,
    Term.rename_binary,Term.rename_zero,renameNum] at body ⊢
  exact Nested.packNumber .zero .zero body

end Runtime
end Tower
end TimeTravelZF.Inaccessible.Induction.NumericBridge