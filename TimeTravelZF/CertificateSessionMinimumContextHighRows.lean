import TimeTravelZF.CertificateSessionMinimumContextUpward
import TimeTravelZF.CertificateSessionPermitLabelsLaw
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
variable {dst : Row n}

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (carryAgreement)
open Copy
namespace Shelf
open ProofTree.Context (owner equalEnv)
open Parametric.Checked (give take)
variable {Y Z : Term n} {src₀ dst₀ : Row n}

namespace Fresh
variable {shelf : Term n}
open Lowering

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.Positive.FirstCut (pairCommand pairEq)
variable {init : Program 1} {rest decide : Program 3} {one : Bool}

namespace Dispatch

namespace Decode
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (proofValue)

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutWidth)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control renaming recover → recoverCurrent
variable {scanner : Program 3}

namespace SourceLog

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutGrade)

namespace Schedule

namespace Controller
variable {emit : Program 3}

namespace Labels
open Transfer.Dest
open Cert.Vault.Special.Mixed (selectLive selectZero)
open Depth.Ledger
variable {labels : Term n}

namespace Active
open ObjectWalk ObjectWalk.Joint
open Travel.Agreement.Occurrence
open Nested.Right (moved projections renew)


namespace Edges
open Travel.Birth (boundedEdge)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control
  (projectEdge unpackEdge birthEdge chargeEdge)
open Ledger.Facts (pt)

namespace Source

namespace Selected
open Separate
open Support.Check.Origin (leftHole rightHole)

namespace Tail
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (leftGeometry riseReturned syncSaved)

namespace Book
open Store (ctxOf xsOf pageOf)

namespace Collection

namespace Cross
namespace Vault
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
open Support.Check (rep)
open Collection.Service (modeCode modeEq)
variable {args vals certs origin : Term n} {other alternate : Program 3}
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000
open Shelf (liveTree returnedTree)
open Support.Check.Scope (argsOf bodyOf)
open Support.Check (chosen)
variable {tape : Term n} {ρ : Program 2}
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (returned)
open Annotation (consEq)
open Store (frameOf)
open Reindex

namespace Outer
namespace SetBirth
open Answer.Queue (decision)
open Branch (atBranch)
open Ledger
open Travel (snoc)
variable {next : Term n}

open Numeric
open Forward (tickets)
open Theory.Compile.TowerReplay (rules)

namespace Loaded
namespace Permit
open Replay Replay.SetReply Replay.SetReply.Ticket
open Replay.SetReply.Ticket.MobilePair
set_option maxHeartbeats 900000
set_option pp.maxSteps 220


namespace HighPairFilter

open Arithmetic.Certificate.Parameter
set_option maxHeartbeats 3000000
open PairFilter (changeLog addPage)
def carry (eq : Proof Δ (.eq (Generate.decode s).log
      (Common.roofs k (header g) (Generate.decode v)).log))
    (old : Proof Δ (PairFilter.retained k N (Generate.decode v).log (Generate.decode v).board labels log)) :
    Proof Δ (PairFilter.retained k N (Generate.decode s).log (Generate.decode s).board (padLabels labels 2) log) := by
  let src := Generate.decode v
  let b := debit src.board
  let u := Series.body k (header g).budget src.log b (.numeral k) 1
  have ext : Proof Δ (PairFilter.retained k N src.log src.board (padLabels labels 2) log) :=
    SetLog.advance (fun h => h) (fun hit => padKeep 2 hit) old
  have first := addPage u (changeLog b (.refl src.log) ext)
  exact changeLog _ eq (addPage u first)

def law (k : Nat) (σ : Fin 5 → Term n) :=
  let g := σ 0
  let src := Generate.decode (σ 1)
  let dst := Generate.decode (σ 2)
  let labels := σ 3
  let log := σ 4
  let N := (header g).budget
  Formula.imp (.eq dst.log (Common.roofs k (header g) src).log)
    (.imp (PairFilter.retained k N src.log src.board labels log)
      (PairFilter.retained k N dst.log dst.board (padLabels labels 2) log))

def proof (k : Nat) : Proof [] (law k Term.var) :=
  .impIntro (.impIntro (carry (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

set_option linter.unusedSimpArgs false in
theorem lawSub (σ : Fin 5 → Term n) : (law k Term.var).subst σ = law k σ := by
  simp only [law,Formula.subst,Term.subst]
  (subst_formulas PairFilter.retained SetLog.valid)
  all_goals simp only [padLabels,Travel.snoc,TreeScan.push,Travel.size,Generate.decode,
    History.header,fst,snd,Common.roofs,History.pairRow,History.seriesSubst,numberSubst,chargedBody,
    Target.body,Target.pair,parts,charge,Command.pointer,companions,controls,Travel.pair,
    Term.subst_zero,Term.subst_one,Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst]
  all_goals rfl

def applyAt {S : Arithmetic.Certificate.Parameter.Slot 2}
    (bound : Arithmetic.Certificate.Parameter.Slot.formulaPeak (law k Term.var) < S.arity)
    (σ : Fin 5 → Term n) : Procedure S Δ (law k σ) := by
  rw [← lawSub]
  exact .fixed σ (proof k) bound

end HighPairFilter

namespace HighPairScan

open Arithmetic.Certificate.Parameter
set_option maxHeartbeats 3000000



def carry (eq : Proof Δ (.eq (Generate.decode s).log
      (Common.roofs k (header g) (Generate.decode v)).log))
    (pages : Proof Δ (Identity.archive k (Generate.decode v).log))
    (len : Proof Δ (.eq (size labels) (size (Generate.decode v).log)))
    (old : Proof Δ (PairScan.before k (header g).budget (Generate.decode v).log labels tape table log shelf)) :
    Proof Δ (Vault.Scan.holds k (padLabels labels 2) (padLabels tape 2)
      (Generate.decode s).log log shelf) := by
  let src := Generate.decode v
  let b := debit src.board
  let u := Series.body k (header g).budget src.log b (.numeral k) 1
  refine Vault.grow ?_ (Vault.twice _ _ _) len pages (.conjLeft old)
    (.conjLeft (.conjRight old)) (Vault.twice _ _ _)
    (extendBound (Vault.longer _ _) (Vault.longer _ _)) (.conjRight (.conjRight old))
  intro A j x hit
  exact (mapTwo Lists.lookup (PRA.under A eq) (.refl j)).eqTrans
    (Travel.Birth.old (cell u .zero) (Travel.Birth.old (cell b .zero) hit))

def law (k : Nat) (σ : Fin 8 → Term n) :=
  let g := σ 0
  let src := Generate.decode (σ 1)
  let dst := Generate.decode (σ 2)
  let labels := σ 3
  let tape := σ 4
  let table := σ 5
  let log := σ 6
  let shelf := σ 7
  Formula.imp (.eq dst.log (Common.roofs k (header g) src).log)
    (.imp (Identity.archive k src.log)
      (.imp (.eq (size labels) (size src.log))
        (.imp (PairScan.before k (header g).budget src.log labels tape table log shelf)
          (Vault.Scan.holds k (padLabels labels 2) (padLabels tape 2) dst.log log shelf))))
def proof (k : Nat) : Proof [] (law k Term.var) :=
  .impIntro (.impIntro (.impIntro (.impIntro (carry
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))


set_option linter.unusedSimpArgs false in
theorem lawSub (σ : Fin 8 → Term n) : (law k Term.var).subst σ = law k σ := by
  simp only [law,Formula.subst,Term.subst]
  (subst_formulas Identity.archive PairScan.before Store.holds Book.holds Vault.Scan.holds)
  all_goals simp only [padLabels,Travel.snoc,TreeScan.push,Travel.size,Generate.decode,
    History.header,fst,snd,Common.roofs,History.pairRow,History.seriesSubst,numberSubst,chargedBody,
    Target.body,Target.pair,parts,charge,Command.pointer,companions,controls,Travel.pair,
    Term.subst_zero,Term.subst_one,Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst]
  all_goals rfl

def applyAt {S : Arithmetic.Certificate.Parameter.Slot 2}
    (bound : Arithmetic.Certificate.Parameter.Slot.formulaPeak (law k Term.var) < S.arity)
    (σ : Fin 8 → Term n) : Procedure S Δ (law k σ) := by
  rw [← lawSub]
  exact .fixed σ (proof k) bound

end HighPairScan

namespace HighPairTree

open Arithmetic.Certificate.Parameter
set_option maxHeartbeats 3000000


def inputsAt (k : Nat) (g v s labels tape table log w ctx xs cs : Term n) :=
  let src := Generate.decode v
  let dst := Generate.decode s
  let ref := Common.roofs k (header g) src
  Formula.conj (.eq dst.log ref.log)
    (.conj (.eq dst.board ref.board)
    (.conj (Identity.state k src.log src.board)
    (.conj (Inputs.inRange src.log .zero)
    (.conj (.eq (size labels) (size src.log))
      (ArithmeticSeed.rows k (header g).budget table src.log src.board log labels tape w ctx xs cs)))))

def carry (h : Proof Δ (inputsAt k g v s labels tape table log w ctx xs cs)) :
    let dst := Generate.decode s
    Proof Δ (ArithmeticSeed.rows k (header g).budget table dst.log dst.board log
      (padLabels labels 2) (padLabels tape 2) w ctx xs cs) := by
  let r := Generate.decode v
  let b := debit r.board
  let u := Series.body k (header g).budget r.log b (.numeral k) 1
  have pages := Proof.conjLeft h
  have board := Proof.conjLeft (Proof.conjRight h)
  have body := Proof.conjRight (Proof.conjRight h)
  have sync := Proof.conjRight (Proof.conjRight body)
  have rows := Proof.conjRight sync
  have tail := Proof.conjRight rows
  have track : Proof Δ (Unary.tracking k (header g).budget table r.log r.board log (size log)
      labels w ctx xs cs) :=
    .conjIntro (.conjLeft body) (.conjIntro (.conjLeft (.conjRight body))
      (.conjIntro (.conjLeft sync) (.conjIntro (.conjLeft rows) (.conjLeft tail))))
  have paid := Unary.charge track
  have growth := Common.trackRoofs 2 paid
  have out := Proof.conjRight (Proof.conjRight (Proof.conjRight growth))
  have first := Refill.draw (Series.flag 0) (.numeral k) .one (.binary (Machine.upperEdges k) b (.numeral k))
    paid (Refill.charge track (.conjRight (.conjRight tail)))
  have mid := Common.trackRoofs 1 paid
  have second := Refill.draw (Series.flag 1) (.numeral k) .one (.binary (Machine.upperEdges k) u (.numeral k)) mid first
  have view := Paste.viewEq k pages board
  exact .conjIntro (Shelf.rows (.conjLeft out)
    (fun hit => Nested.change (PRA.under _ pages) (PRA.under _ board) hit))
    (.conjIntro (Tail.change view (.conjRight out))
      (.conjIntro (.conjLeft (.conjRight tail))
        (Vault.Scan.retag view (.refl _) (.refl _) (.refl _) (.refl _) second)))

def law (k : Nat) (σ : Fin 11 → Term n) :=
  let dst := Generate.decode (σ 2)
  Formula.imp (inputsAt k (σ 0) (σ 1) (σ 2) (σ 3) (σ 4) (σ 5) (σ 6) (σ 7) (σ 8) (σ 9) (σ 10))
    (ArithmeticSeed.rows k (header (σ 0)).budget (σ 5) dst.log dst.board (σ 6)
      (padLabels (σ 3) 2) (padLabels (σ 4) 2) (σ 7) (σ 8) (σ 9) (σ 10))

def proof (k : Nat) : Proof [] (law k Term.var) :=
  .impIntro (carry (.logical (.premise .zero)))

set_option linter.unusedSimpArgs false in
theorem lawSub (σ : Fin 11 → Term n) : (law k Term.var).subst σ = law k σ := by
  simp only [law,Formula.subst,Term.subst]
  (subst_formulas inputsAt Identity.state Inputs.inRange ArithmeticSeed.rows Shelf.valid Tail.checks Deep.aligned Vault.checked)
  all_goals simp only [padLabels,Travel.snoc,TreeScan.push,Travel.size,Generate.decode,
    History.header,fst,snd,Common.roofs,History.pairRow,History.seriesSubst,numberSubst,chargedBody,
    Target.body,Target.pair,parts,charge,Command.pointer,companions,controls,Travel.pair,
    Term.subst_zero,Term.subst_one,Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst]
  all_goals rfl

def applyAt {S : Arithmetic.Certificate.Parameter.Slot 2}
    (bound : Arithmetic.Certificate.Parameter.Slot.formulaPeak (law k Term.var) < S.arity)
    (σ : Fin 11 → Term n) : Procedure S Δ (law k σ) := by
  rw [← lawSub]
  exact .fixed σ (proof k) bound

end HighPairTree

namespace HighPairFunding

open Arithmetic.Certificate.Parameter
set_option maxHeartbeats 3000000

def carry (eq : Proof Δ (.eq (Generate.decode s).log
      (Common.roofs k (header g) (Generate.decode v)).log))
    (state : Proof Δ (Identity.state k (Generate.decode v).log (Generate.decode v).board))
    (pos : Proof Δ (Inputs.inRange (Generate.decode v).log .zero))
    (old : Proof Δ (fundedPages k labels tape (header g).budget (Generate.decode v).log table log)) :
    Proof Δ (fundedPages k (padLabels labels 2) (padLabels tape 2)
      (header g).budget (Generate.decode s).log table log) := by
  let src := Generate.decode v
  let b := debit src.board
  let u := Series.body k (header g).budget src.log b (.numeral k) 1
  have first := SetBirth.blank b .zero pos (.conjRight state) old
  have second := SetBirth.blank u .zero (Clocked.appended _ _)
    (Identity.store (Prefix.Check.debitState state)) first
  exact SetBirth.move eq second

def law (k : Nat) (σ : Fin 7 → Term n) :=
  let g := σ 0
  let src := Generate.decode (σ 1)
  let dst := Generate.decode (σ 2)
  let labels := σ 3
  let tape := σ 4
  let table := σ 5
  let log := σ 6
  let N := (header g).budget
  Formula.imp (.eq dst.log (Common.roofs k (header g) src).log)
    (.imp (Identity.state k src.log src.board)
      (.imp (Inputs.inRange src.log .zero)
        (.imp (fundedPages k labels tape N src.log table log)
          (fundedPages k (padLabels labels 2) (padLabels tape 2) N dst.log table log))))

def proof (k : Nat) : Proof [] (law k Term.var) :=
  .impIntro (.impIntro (.impIntro (.impIntro (carry
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))

set_option linter.unusedSimpArgs false in
theorem lawSub (σ : Fin 7 → Term n) : (law k Term.var).subst σ = law k σ := by
  simp only [law,Formula.subst,Term.subst]
  (subst_formulas Identity.state Inputs.inRange fundedPages)
  all_goals simp only [padLabels,Travel.snoc,TreeScan.push,Travel.size,Generate.decode,
    History.header,fst,snd,Common.roofs,History.pairRow,History.seriesSubst,numberSubst,chargedBody,
    Target.body,Target.pair,parts,charge,Command.pointer,companions,controls,Travel.pair,
    Term.subst_zero,Term.subst_one,Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst]
  all_goals rfl

def applyAt {S : Arithmetic.Certificate.Parameter.Slot 2}
    (bound : Arithmetic.Certificate.Parameter.Slot.formulaPeak (law k Term.var) < S.arity)
    (σ : Fin 7 → Term n) : Procedure S Δ (law k σ) := by
  rw [← lawSub]
  exact .fixed σ (proof k) bound

end HighPairFunding

end Permit
end Loaded
end SetBirth
end Outer
end Vault
end Cross

end Collection

end Book

end Tail

end Selected

end Source

end Edges

end Active

end Labels

end Controller

end Schedule

end SourceLog

end Decode

end Dispatch

end Fresh
end Shelf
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
