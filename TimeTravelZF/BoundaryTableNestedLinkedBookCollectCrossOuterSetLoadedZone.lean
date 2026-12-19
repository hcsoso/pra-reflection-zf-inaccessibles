import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedReach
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
namespace Zone
open Region.Archive (replaceControls rewriteState addRoof)
set_option pp.maxSteps 200
set_option maxHeartbeats 720000

theorem substState {m : Nat} (σ : Fin n → Term m) (k : Nat) (p b : Term n) :
    (Region.Archive.state k p b).subst σ = Region.Archive.state k (p.subst σ) (b.subst σ) := by
  simp only [Region.Archive.state,Identity.state,Identity.board,Identity.coherent,Identity.good,Color.valid,
    Identity.view,Identity.colors,mapped,Grid.indices,width,parts,Region.safe,Region.board,Region.valid,down,
    Region.Marks.state,Region.Marks.valid,companions,Identity.archive,Identity.Picture.all,
    Region.Archive.archive,Entries.allAt,Inputs.passes,Inputs.bad,size,pair,fst,snd,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero]

theorem qf (k : Nat) (p b : Term n) : QuantifierFree (Region.Archive.state k p b) :=
  .conj (by repeat' first | apply QuantifierFree.conj | exact .eq _ _ | apply QuantifierFree.imp | exact .falsum) (.conj (.conj (.eq _ _) (.eq _ _)) (.eq _ _))

def debitState (old : Proof Δ (Region.Archive.state k p b)) : Proof Δ (Region.Archive.state k p (debit b)) :=
  replaceControls _ (rewriteState (.refl _) (Frame.unpack b).symmEq
    old)

def insert (M c : Term n) (hx : Proof Δ (inBoard k b x)) (old : Proof Δ (Region.Archive.state k p b)) :
    Proof Δ (Region.Archive.state k (savedPage p b) (Numerals.put k M p b c x)) :=
  Region.Archive.planned M c old (insertPlan hx)

def issued (cfg : Header n) (hx : Proof Δ (History.Insertion.allowed k src x))
    (old : Proof Δ (Region.Archive.state k src.log src.board)) :
    Proof Δ (Region.Archive.state k (History.Insertion.issue k cfg src x).log (History.Insertion.issue k cfg src x).board) :=
  addRoof _ _ _ (addRoof _ _ _ (insert _ _ (.conjLeft (.conjRight hx)) (debitState old)))

def rowLaw (k : Nat) (M p b x i : Term n) :=
  Formula.imp (.conj (inBoard k b x) (Region.Archive.state k p b)) (Region.Archive.state k (Numerals.pagesAt k M p b x i) (Numerals.boardAt k M p b x i))

def rowStart (k : Nat) (M p b x : Term n) : Proof Δ (rowLaw k M p b x .zero) := by
  have h : Proof ((.conj (inBoard k b x) (Region.Archive.state k p b)) :: Δ) (.conj (inBoard k b x) (Region.Archive.state k p b)) := .logical (.premise .zero)
  have hx := Proof.conjLeft h
  exact .impIntro (rewriteState (leftField (readBack (firstOutput M p hx))) (rightField (readBack (firstOutput M p hx))) (insert _ _ hx (.conjRight h)))

def rowStep (ih : Proof Δ (rowLaw k M p b x i)) :
    Proof Δ (rowLaw k M p b x (.unary .succ i)) := by
  have h : Proof ((.conj (inBoard k b x) (Region.Archive.state k p b)) :: Δ) (.conj (inBoard k b x) (Region.Archive.state k p b)) := .logical (.premise .zero)
  have hx := Proof.conjLeft h
  exact .impIntro (rewriteState (leftField (readBack (nextOutput (Numerals.success M p i hx)))) (rightField (readBack (nextOutput (Numerals.success M p i hx)))) (insert _ _ (Numerals.active (Numerals.success M p i hx)) (.impElim (PRA.under _ ih) h)))

theorem rowSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (M p b x i : Term n) :
    (rowLaw k M p b x i).subst σ =
      rowLaw k (M.subst σ) (p.subst σ) (b.subst σ) (x.subst σ) (i.subst σ) := by
  simp only [rowLaw,Formula.subst,substState,inBoard,Internal.lower,Numerals.boardAt,Numerals.pagesAt,Numerals.output,Permanent.run,runBatch,Target.pair,Numerals.batchCode,width,pair,
    tl,fst,snd,Term.subst_binary,Term.subst_ternary,Term.subst_unary]

def rowAll (k : Nat) (M p b x i : Term n) : Proof Δ (rowLaw k M p b x i) := by
  let A := rowLaw k (rise M) (rise p) (rise b) (rise x) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (.conj (.eq _ _) (qf _ _ _)) (qf _ _ _)) ?_ ?_
    · simp only [A,Formula.instantiate,rowSubst,dropRise,Term.subst,Fin.cases_zero]
      exact rowStart k M p b x
    · simp only [A,atSuccessor,rowSubst,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (rowStep (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,rowSubst,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i all

def roofLaw (k : Nat) (M p b i : Term n) :=
  Formula.imp (Region.Archive.state k p b) (Region.Archive.state k (Series.Dynamic.pagesAt k M p b i) (Series.Dynamic.boardAt k M p b i))

def roofStart (k : Nat) (M p b : Term n) : Proof Δ (roofLaw k M p b .zero) := by
  have h : Proof ((Region.Archive.state k p b) :: Δ) (Region.Archive.state k p b) := .logical (.premise .zero)
  exact .impIntro (rewriteState (Series.Dynamic.initialPages k M p b) (Series.Dynamic.initialBoard k M p b) (addRoof _ _ _ h))

def roofAdvance (ih : Proof Δ (roofLaw k M p b i)) :
    Proof Δ (roofLaw k M p b (.unary .succ i)) := by
  have h : Proof ((Region.Archive.state k p b) :: Δ) (Region.Archive.state k p b) := .logical (.premise .zero)
  exact .impIntro (rewriteState (Series.Dynamic.nextPages k M p b i) (Series.Dynamic.nextBoard k M p b i) (addRoof _ _ _ (.impElim (PRA.under _ ih) h)))

theorem roofSubst {m : Nat} (σ : Fin n → Term m) (k : Nat) (M p b i : Term n) :
    (roofLaw k M p b i).subst σ =
      roofLaw k (M.subst σ) (p.subst σ) (b.subst σ) (i.subst σ) := by
  simp only [roofLaw,Formula.subst,substState,Series.Dynamic.boardAt,Series.Dynamic.pagesAt,Series.Dynamic.output,Permanent.run,runBatch,Target.pair,Series.Dynamic.batchCode,pair,
    tl,fst,snd,Term.subst_binary,Term.subst_unary]

def roofAll (k : Nat) (M p b i : Term n) : Proof Δ (roofLaw k M p b i) := by
  let A := roofLaw k (rise M) (rise p) (rise b) (.var 0)
  have all : Proof Δ (.all A) := by
    refine .induction A (.imp (qf _ _ _) (qf _ _ _)) ?_ ?_
    · simp only [A,Formula.instantiate,roofSubst,dropRise,Term.subst,Fin.cases_zero]
      exact roofStart k M p b
    · simp only [A,atSuccessor,roofSubst,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (roofAdvance (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,roofSubst,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i all


end Zone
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
