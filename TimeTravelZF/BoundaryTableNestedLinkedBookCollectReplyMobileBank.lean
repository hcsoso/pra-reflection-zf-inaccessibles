import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyMobileKeep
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

namespace Replay
namespace SetReply
open Reindex
open Shelf (liveTree returnedTree)
open Support.Check.Origin (insMatrix colMatrix colHole)
open Support.Check.Scope (bodyOf argsOf)
variable {args vals certs origin : Term n} {fallback other alternate : Program 3}

namespace Ticket
variable {tape : Term n} {ρ : Program 2}
open Support.Check.Origin (label)

namespace MobilePair
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

namespace Bank
open Seal
open Path.Copy (L)

/-- The saved proof is checked on the actual board at its issue time.
Its own membership references are strictly older. -/
def atTick (k : Nat) (labels tape N p table log j u w f x c : Term n) :=
  let b := Env.get p j
  Formula.conj (Travel.slot (archive k p) j u)
    (.conj (certified k N table p b log labels w f x c)
      (MobilePair.Tree.ok k labels tape j (snapshot k p b) c))

def row (k : Nat) (labels tape N p table log z : Term n) :=
  let data := fst (rhs z)
  let b := snd (rhs z)
  Formula.imp (nonzeroTerm z) (atTick k labels tape N p table log (lhs z) (fst b)
    (fst (snd b)) (fst (snd (snd b))) (fst (snd (snd data))) (snd (snd (snd data))))

def schema (k : Nat) : Formula 7 := row k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)
set_option maxHeartbeats 1000000 in
theorem free (k : Nat) : QuantifierFree (schema k) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .falsum | exact .eq _ _

set_option maxHeartbeats 1800000 in
theorem inst (labels tape N p table log z : Term n) :
    (schema k).subst (Seal.Records.values labels tape N p table log z) = row k labels tape N p table log z := by
  simp only [schema,row,atTick,nonzeroTerm,Formula.neg,certified,archived,Nested.tree,Parametric.valid,Parametric.value,ProofTree.child,ProofTree.stamp,TreeScan.node,Cert.header,Cert.pointer,Cert.details,ProofTree.config,Synthesis.guards,Head.guards,Ledger.Physical.ok,Ledger.Physical.value,TreeCheck.ok,TreeCheck.value,Deep.ok,Deep.value,MobilePair.Tree.ok,MobilePair.Tree.value,Travel.slot,Env.get,Travel.mapped,Grid.indices,Nested.world,snapshot,archive,Prefix.Check.paged,Prefix.Check.body,Prefix.Check.entries,parts,controls,width,size,pair,fst,snd,lhs,rhs,tl,hd,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,Term.subst]
  all_goals rfl

def inspect (k : Nat) : Program 2 := .comp (Test.code (schema k)) Seal.Records.fields

def equation (labels tape N p table log z : Term n) :
    Proof Δ (.eq (.binary (inspect k) z (Seal.Records.params labels tape N p table log))
      (.app (Test.code (schema k)) (Seal.Records.values labels tape N p table log z))) := by
  let ts := Path.binaryArgs z (Seal.Records.params labels tape N p table log)
  have a : Proof Δ (.eq (.app (.proj 0) ts) z) := .equation (.proj 0 ts)
  have b : Proof Δ (.eq (.app (.proj 1) ts) (Seal.Records.params labels tape N p table log)) := .equation (.proj 1 ts)
  have cfg := Path.Copy.R b
  refine Proof.replaceArgs (f := Test.code (schema k)) (xs := argumentTerms ts Seal.Records.fields)
    (ys := Seal.Records.values labels tape N p table log z) (.equation (.comp _ Seal.Records.fields ts)) ?_
  exact consEq (Path.Copy.L (Path.Copy.L b)) (consEq (Path.Copy.R (Path.Copy.L b)) (consEq (Path.Copy.L cfg) (consEq (Path.Copy.L (Path.Copy.R cfg))
    (consEq (Path.Copy.L (Path.Copy.R (Path.Copy.R cfg))) (consEq (Path.Copy.R (Path.Copy.R (Path.Copy.R cfg))) (consEq a (fun i => Fin.elim0 i)))))))

def encode (h : Proof Δ (row k labels tape N p table log z)) :
    Proof Δ (Entries.valid (inspect k) (Seal.Records.params labels tape N p table log) z) := by
  rw [← inst] at h
  exact (equation (k := k) _ _ _ _ _ _ _).eqTrans ((Test.correct _ (free k)).give h)

def decode (h : Proof Δ (Entries.valid (inspect k) (Seal.Records.params labels tape N p table log) z)) :
    Proof Δ (row k labels tape N p table log z) := by
  rw [← inst]
  exact (Test.correct _ (free k)).take ((equation (k := k) _ _ _ _ _ _ _).symmEq.eqTrans h)

def valid (k : Nat) (labels tape N p table log : Term n) :=
  Entries.allAt (inspect k) tape (Seal.Records.params labels tape N p table log)

def raw (k : Nat) : Formula 12 := atTick k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11)
set_option maxHeartbeats 1000000 in
theorem rawFree (k : Nat) : QuantifierFree (raw k) := by
  repeat' first | apply QuantifierFree.conj | exact .eq _ _

set_option maxHeartbeats 1800000 in
theorem rawInst (labels tape N p table log tick₁ u w f x c : Term n) :
    (raw k).subst (Seal.Records.args labels tape N p table log tick₁ u w f x c) = atTick k labels tape N p table log tick₁ u w f x c := by
  simp only [raw,atTick,certified,archived,Nested.tree,Parametric.valid,Parametric.value,ProofTree.child,ProofTree.stamp,TreeScan.node,Cert.header,Cert.pointer,Cert.details,ProofTree.config,Synthesis.guards,Head.guards,Ledger.Physical.ok,Ledger.Physical.value,TreeCheck.ok,TreeCheck.value,Deep.ok,Deep.value,MobilePair.Tree.ok,MobilePair.Tree.value,Travel.slot,Env.get,Travel.mapped,Grid.indices,Nested.world,snapshot,archive,Prefix.Check.paged,Prefix.Check.body,Prefix.Check.entries,parts,controls,width,size,pair,fst,snd,lhs,rhs,tl,hd,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,Term.subst_one,Term.subst]
  all_goals rfl

def change {tick₁' u' w' f' x' c' : Term n}
    (K : Proof Δ (.eq tick₁ tick₁')) (U : Proof Δ (.eq u u')) (W : Proof Δ (.eq w w'))
    (F : Proof Δ (.eq f f')) (X : Proof Δ (.eq x x')) (C : Proof Δ (.eq c c'))
    (h : Proof Δ (atTick k labels tape N p table log tick₁ u w f x c)) :
    Proof Δ (atTick k labels tape N p table log tick₁' u' w' f' x' c') := by
  rw [← rawInst] at h ⊢
  refine Annotation.transport (rawFree k) ?_ h
  exact consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq K (consEq U (consEq W (consEq F (consEq X (consEq C (fun i => Fin.elim0 i))))))))))))

def store (h : Proof Δ (atTick k labels tape N p table log tick₁ u w f x c)) :
    Proof Δ (row k labels tape N p table log (Seal.record tick₁ (Seal.payload i j (pair x c)) (Seal.Records.body u w f c))) := by
  have eq := tailEq (Δ := Δ) (.numeral 1) (pair tick₁ (pair (Seal.payload i j (pair x c)) (Seal.Records.body u w f c)))
  have rest := Annotation.tail eq
  have data := Annotation.head rest
  have block := Annotation.tail rest
  have frame := Annotation.tail block
  have arg := Annotation.tail frame
  exact .impIntro (PRA.under _ (change (Annotation.head eq).symmEq (Annotation.head block).symmEq
    (Annotation.head frame).symmEq (Annotation.head arg).symmEq
    (Annotation.head (Annotation.tail (Annotation.tail data))).symmEq
    (Annotation.tail (Annotation.tail (Annotation.tail data))).symmEq h))

def fetch (old : Proof Δ (valid k labels tape N p table log)) (hit : Proof Δ (Seal.ticket tape bound tick₁ x)) :
    let b := Seal.content tape tick₁
    Proof Δ (atTick k labels tape N p table log tick₁ (fst b) (fst (snd b)) (fst (snd (snd b)))
      (fst (snd (snd x))) (snd (snd (snd x)))) := by
  have lookup := decode (Entries.get old (Proof.conjRight hit))
  have prior := Proof.impElim lookup (nodeLive _ _)
  have eq := tailEq (Δ := Δ) (.numeral 1) (pair tick₁ (pair x (Seal.content tape tick₁)))
  have rest := Annotation.tail eq
  have block := Annotation.tail rest
  have frame := mapOne .rightCode block
  have arg := mapOne .rightCode frame
  exact change (Annotation.head eq) (mapOne .leftCode block) (mapOne .leftCode frame)
    (mapOne .leftCode arg)
    (mapOne .leftCode (mapOne .rightCode (mapOne .rightCode (Annotation.head rest))))
    (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode (Annotation.head rest)))) prior

set_option maxHeartbeats 800000 in
def lookup (old : Proof Δ (valid k labels tape N p table log)) (h : Proof Δ (Seal.check s tape bound i j e)) :
    Proof Δ (.conj (Internal.lower bound (.unary .succ (Seal.Records.tick s e)))
      (atTick k labels tape N p table log (Seal.Records.tick s e) (Seal.Records.savedPage s tape e)
        (Seal.Records.savedFrame s tape e) (Seal.Records.savedFormula s tape e) (fst (Seal.Records.savedArg e)) (snd (Seal.Records.savedArg e)))) := by
  have hit := Proof.conjRight (Proof.conjRight (Proof.conjRight h))
  exact .conjIntro (.conjLeft hit) (fetch old hit)

def weakenTick (old : Proof Δ (atTick k labels tape N p table log j u w f x c)) :
    Proof Δ (Ticket.atTick k labels tape N p table log j u w f x c) := by
  have data := Proof.conjRight old
  exact .conjIntro (.conjLeft old) (.conjIntro (.conjLeft data)
    (Weaken.extract (.conjLeft (.conjLeft data)) (.conjRight data)))

def weaken (old : Proof Δ (valid k labels tape N p table log)) :
    Proof Δ (Ticket.valid k labels tape N p table log) := by
  let cfg := Seal.Records.params labels tape N p table log
  let i := Inputs.witness (Entries.step (Ticket.inspect k)) (size tape) (pair tape cfg)
  let P := Inputs.inRange tape i
  let Q := nonzeroTerm (Env.get tape i)
  have hit := Inputs.available (Δ := P :: Δ) (g := tape) (i := i) assumeEq
  have data := Proof.impElim (PRA.under Q (decode (Entries.get (PRA.under P old) hit))) (branchAssumption _)
  exact Entries.build (.impIntro (Ticket.encode (.impIntro (weakenTick data))))

end Bank
end MobilePair
end Ticket
end SetReply
end Replay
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
