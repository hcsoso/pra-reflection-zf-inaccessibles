import TimeTravelZF.BoundaryTableNestedLinkedBookCollectCrossOuterSetLoadedAudit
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
open ClosedUse (form)
set_option maxHeartbeats 520000
set_option pp.maxSteps 210
set_option linter.unusedSimpArgs false

def identifies (r : Request) (f w : Term n) :=
  Formula.conj (.eq (fst w) (tagTerm (r.index+1) .zero)) (.eq f (form r.body))

def accepts (k : Nat) (f pc w ctx xs ann refs u : Term n) :=
  let os := Env.obj w
  Formula.conj (.imp (identifies .roofs f w).neg (identifies .collection f w))
    (.conj (.eq os (TreeScan.push (hd os) (tl os))) (.conj (slotBound k (hd os))
      (.conj (.eq pc .zero) (.conj (.eq ctx .zero) (.conj (.eq xs .zero)
        (.conj (.eq ann .zero) (.conj (.eq refs .zero) (nonzeroTerm (fst (snd (snd u)))))))))))


open Aux.Boundary (rawQ lowHit rawAnswer)

def graphFormula : Aux.F := .ex (.neg (rawQ 1 2 0))
def counterFormula : Aux.F :=
  .ex (.conj (.mem 0 3) (.conj (lowHit 0 4 2) (.neg (rawAnswer 0 1 2))))

def tagFor (m : Nat) (A₀ : Aux.F) (f w : Term n) :=
  Formula.conj (.eq (fst w) (tagTerm m .zero)) (.eq f (form A₀))

def follows (f pc w ctx xs ann refs : Term n) :=
  Formula.conj (.imp (tagFor 8 graphFormula f w).neg (tagFor 9 counterFormula f w))
    (.conj (.eq pc .zero) (.conj (.eq ctx .zero) (.conj (.eq xs .zero)
      (.conj (.eq ann .zero) (.eq refs .zero)))))

def admitted (k : Nat) (f pc w ctx xs ann refs u : Term n) :=
  Formula.imp (accepts k f pc w ctx xs ann refs u).neg (follows f pc w ctx xs ann refs)

def schema (k : Nat) : Formula 8 := admitted k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)
def values (f pc w ctx xs ann refs u : Term n) : Fin 8 → Term n :=
  Fin.cases f (Fin.cases pc (Fin.cases w (Fin.cases ctx (Fin.cases xs (Fin.cases ann (Fin.cases refs (Fin.cases u Fin.elim0)))))))

theorem free (k : Nat) : QuantifierFree (schema k) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _ | exact .falsum

theorem subst (k : Nat) (f pc w ctx xs ann refs u : Term n) :
    (schema k).subst (values f pc w ctx xs ann refs u) = admitted k f pc w ctx xs ann refs u := by
  have num (m : Nat) : Term.subst (values f pc w ctx xs ann refs u) (.numeral m) = .numeral m := by
    induction m with
    | zero => simp only [Term.numeral,Term.subst_zero]
    | succ m ih => simp only [Term.numeral,Term.subst_unary,ih]
  simp only [schema,values,admitted,follows,tagFor,accepts,identifies,nonzeroTerm,snd,Formula.neg,slotBound,Internal.lower,Env.obj,form,
    fst,tagTerm,hd,tl,TreeScan.push,num,Formula.subst,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,Term.subst,Fin.cases_zero]
  rfl

def fields : Arguments 1 8 :=
  let L := fun x : Program 1 => leftCode.apply₁ x
  let R := fun x : Program 1 => rightCode.apply₁ x
  let mid := R (R (.proj 0))
  let info := L mid
  let saved := L (R mid)
  let ctx := R saved
  .cons (L (R (.proj 0))) (.cons (L (R (R info))) (.cons (R (R (R (R info))))
    (.cons (L ctx) (.cons (L (R ctx)) (.cons (R (R ctx))
    (.cons (R (R mid)) (.cons (L saved) .nil)))))))

def code (k : Nat) : Program 1 := .comp (Test.code (schema k)) fields

def equation (k : Nat) (idx f j v pc l w u ctx xs ann refs : Term n) :
    let row := Cert.Vault.Special.Mixed.item idx f j v pc l w u ctx xs ann refs
    Proof Δ (.eq (.unary (code k) row) (.app (Test.code (schema k)) (values f pc w ctx xs ann refs u))) := by
  let row := Cert.Vault.Special.Mixed.item idx f j v pc l w u ctx xs ann refs
  let ys : Fin 1 → Term n := Fin.cases row Fin.elim0
  have node : Proof Δ (.eq (.app (.proj 0) ys) row) := .equation (.proj 0 ys)
  have nodeR := (unaryComp .rightCode _ ys node).eqTrans (pairFields.right _ _)
  have nodeRL := (unaryComp .leftCode _ ys nodeR).eqTrans (pairFields.left _ _)
  have nodeRR := (unaryComp .rightCode _ ys nodeR).eqTrans (pairFields.right _ _)
  have nodeRRL := (unaryComp .leftCode _ ys nodeRR).eqTrans (pairFields.left _ _)
  have nodeRRLR := (unaryComp .rightCode _ ys nodeRRL).eqTrans (pairFields.right _ _)
  have nodeRRLRR := (unaryComp .rightCode _ ys nodeRRLR).eqTrans (pairFields.right _ _)
  have nodeRRLRRL := (unaryComp .leftCode _ ys nodeRRLRR).eqTrans (pairFields.left _ _)
  have nodeRRLRRR := (unaryComp .rightCode _ ys nodeRRLRR).eqTrans (pairFields.right _ _)
  have nodeRRLRRRR := (unaryComp .rightCode _ ys nodeRRLRRR).eqTrans (pairFields.right _ _)
  have nodeRRR := (unaryComp .rightCode _ ys nodeRR).eqTrans (pairFields.right _ _)
  have nodeRRRL := (unaryComp .leftCode _ ys nodeRRR).eqTrans (pairFields.left _ _)
  have nodeRRRLR := (unaryComp .rightCode _ ys nodeRRRL).eqTrans (pairFields.right _ _)
  have nodeRRRLRL := (unaryComp .leftCode _ ys nodeRRRLR).eqTrans (pairFields.left _ _)
  have nodeRRRLRR := (unaryComp .rightCode _ ys nodeRRRLR).eqTrans (pairFields.right _ _)
  have nodeRRRLRRL := (unaryComp .leftCode _ ys nodeRRRLRR).eqTrans (pairFields.left _ _)
  have nodeRRRLRRR := (unaryComp .rightCode _ ys nodeRRRLRR).eqTrans (pairFields.right _ _)
  have page₀ := (unaryComp .leftCode _ ys nodeRRRL).eqTrans (pairFields.left _ _)
  have nodeRRRR := (unaryComp .rightCode _ ys nodeRRR).eqTrans (pairFields.right _ _)
  refine Proof.replaceArgs (f := Test.code (schema k)) (xs := argumentTerms ys fields)
    (ys := values f pc w ctx xs ann refs u) (.equation (.comp _ fields ys)) ?_
  exact consEq nodeRL (consEq nodeRRLRRL (consEq nodeRRLRRRR (consEq nodeRRRLRL (consEq nodeRRRLRRL (consEq nodeRRRLRRR (consEq nodeRRRR (consEq page₀ (fun i => Fin.elim0 i))))))))

variable {refs : Term n}

def readRow (idx j : Term n) (h : Proof Δ (.eq (.unary (code k)
    (Cert.Vault.Special.Mixed.item idx f j v pc l w u ctx xs ann refs)) .one)) : Proof Δ (admitted k f pc w ctx xs ann refs u) := by
  rw [← subst]
  exact (Test.correct _ (free k)).take ((equation k _ _ _ _ _ _ _ _ _ _ _ _).symmEq.eqTrans h)

def grantEither (idx j v l u : Term n) (h : Proof Δ (admitted k f pc w ctx xs ann refs u)) :
    Proof Δ (.eq (.unary (code k) (Cert.Vault.Special.Mixed.item idx f j v pc l w u ctx xs ann refs)) .one) := by
  rw [← subst] at h
  exact (equation k _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ (free k)).give h)


def grant (idx j v l u : Term n) (h : Proof Δ (accepts k f pc w ctx xs ann refs u)) :
    Proof Δ (.eq (.unary (code k) (Cert.Vault.Special.Mixed.item idx f j v pc l w u ctx xs ann refs)) .one) :=
  grantEither idx j v l u (.impIntro (.absurd (.impElim (.logical (.premise .zero)) (PRA.under _ h))))

def grantLater (k : Nat) (idx j v l u : Term n) (h : Proof Δ (follows f pc w ctx xs ann refs)) :
    Proof Δ (.eq (.unary (code k) (Cert.Vault.Special.Mixed.item idx f j v pc l w u ctx xs ann refs)) .one) :=
  grantEither idx j v l u (.impIntro (PRA.under _ h))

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
