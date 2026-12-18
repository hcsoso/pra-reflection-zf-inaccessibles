import TimeTravelZF.BoundaryTableNestedLinkedBookCollectLeastRegister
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

namespace Service
namespace Least
namespace Drawing
open Reindex
open Initial.Journal (pack bookAt tokens proofsAt)

def claim (k : Nat) (scanner : Program 3) (A : Aux.F) (N table p b labels a w t i : Term n) :=
  Formula.imp (basis k A N p b w)
    (.imp (onTuple k scanner A N table p b labels a w .zero t)
      (onTuple k scanner A N table p b labels a w i (Initial.Journal.run k A i t N p b w)))

def start (k : Nat) (scanner : Program 3) (A : Aux.F) (N table p b labels a w t : Term n) :
    Proof Δ (claim k scanner A N table p b labels a w t .zero) := by
  let Φ := basis k A N p b w
  let Ψ := onTuple k scanner A N table p b labels a w .zero t
  have eq := Initial.Journal.zero (Δ := Ψ :: Φ :: Δ) k A t N p b w
  have data := mapOne .leftCode eq
  have rest := mapOne .rightCode data
  exact .impIntro (.impIntro (transfer (mapOne .leftCode data) (mapOne .rightCode eq)
    (mapOne .leftCode rest) (mapOne .rightCode rest) (.logical (.premise .zero))))

def progress {A : Aux.F} (member : A ∈ Minimum.Gate.catalog)
    (ih : Proof Δ (claim k scanner A N table p b labels a w t i)) :
    Proof Δ (claim k scanner A N table p b labels a w t (.unary .succ i)) := by
  let Φ := basis k A N p b w
  let Ψ := onTuple k scanner A N table p b labels a w .zero t
  have h : Proof (Ψ :: Φ :: Δ) Φ := .logical (.premise (.succ .zero))
  have old := Proof.impElim (.impElim (PRA.under Ψ (PRA.under Φ ih)) h) (.logical (.premise .zero))
  exact .impIntro (.impIntro (assemble (Initial.Journal.step k A i t N p b w) (tick member h old)))

theorem claimFree (k : Nat) (scanner : Program 3) (A : Aux.F) (N table p b labels a w t i : Term n) :
    QuantifierFree (claim k scanner A N table p b labels a w t i) :=
  .imp (.conj (.conj (.conj (.eq _ _) (.eq _ _)) (.eq _ _))
      (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))
    (.imp (runningFree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (runningFree _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))

theorem substClaim {m : Nat} (σ : Fin n → Term m) (k : Nat) (scanner : Program 3) (A : Aux.F)
    (N table p b labels a w t i : Term n) :
    (claim k scanner A N table p b labels a w t i).subst σ =
      claim k scanner A (N.subst σ) (table.subst σ) (p.subst σ) (b.subst σ)
        (labels.subst σ) (a.subst σ) (w.subst σ) (t.subst σ) (i.subst σ) := by
  simp only [claim,basis,Prefix.Check.stateSubst,Command.pointer,controls,Env.live,Env.obj,Env.peak,
    Internal.lower,width,required,Minimum.goal,tagTerm,val,Term.numeral,onTuple,substRunning,
    bookAt,tokens,proofsAt,Initial.Iterate.values,Initial.Iterate.trees,Initial.Journal.substRun,
    fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero]

def inductionProof (k : Nat) (scanner : Program 3) {A : Aux.F} (member : A ∈ Minimum.Gate.catalog)
    (N table p b labels a w t i : Term n) :
    Proof Δ (claim k scanner A N table p b labels a w t i) := by
  let Φ := claim k scanner A (rise N) (rise table) (rise p) (rise b) (rise labels)
    (rise a) (rise w) (rise t) (.var 0)
  have all : Proof Δ (.all Φ) := by
    refine .induction Φ (claimFree _ _ _ _ _ _ _ _ _ _ _ _) ?_ ?_
    · simp only [Φ,Formula.instantiate,substClaim,dropRise,Term.subst,Fin.cases_zero]
      exact start _ _ _ _ _ _ _ _ _ _ _
    · simp only [Φ,atSuccessor,substClaim,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (progress member (.logical (.premise .zero)))
  simpa only [Φ,Formula.instantiate,substClaim,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim i all

def seed (A : Aux.F) (log shelf w d c : Term n) :=
  Initial.Journal.pack log shelf (TreeScan.push d .zero) (Initial.rootTrees A w d c)

def full (k : Nat) (scanner : Program 3) (A : Aux.F) (N table p b labels a w log shelf d c i : Term n) :=
  let t := Initial.Journal.run k A i (seed A log shelf w d c) N p b w
  Formula.imp (Identity.state k p b)
    (.imp (archiveState k scanner N table p b labels a log shelf)
      (.imp (Initial.seedInput k A N table p b log w d c)
        (onTuple k scanner A N table p b labels a w i t)))

def build {A : Aux.F} (member : A ∈ Minimum.Gate.catalog) (i : Term n)
    (id : Proof Δ (Identity.state k p b))
    (old : Proof Δ (archiveState k scanner N table p b labels a log shelf))
    (h : Proof Δ (Initial.seedInput k A N table p b log w d c)) :
    let t := Initial.Journal.run k A i (seed A log shelf w d c) N p b w
    Proof Δ (onTuple k scanner A N table p b labels a w i t) := by
  have e := Proof.conjRight h
  have budget := Proof.conjLeft (Proof.conjRight (Proof.conjRight e))
  have base : Proof Δ (basis k A N p b w) :=
    .conjIntro id (.conjIntro (.conjLeft h) (.conjIntro (.conjLeft e) budget))
  exact .impElim (.impElim (inductionProof k scanner member N table p b labels a w
    (seed A log shelf w d c) i) base) (assemble (.refl _) (beginRun A id old h))

def fullInPRA (k : Nat) (scanner : Program 3) {A : Aux.F} (member : A ∈ Minimum.Gate.catalog) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (full k scanner A (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))) := by
  repeat apply Proof.allIntro
  exact .impIntro (.impIntro (.impIntro (build member _ (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))

end Drawing
end Least
end Service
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
