import TimeTravelZF.BoundaryTIProvenanceFrozenTowerCases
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
open Answer.Queue (decision)
open Branch (atBranch)
variable {gate₀ : Program 1} {step₀ : Program 3}
namespace ControllerSite
open Quoted (onCell openInstance)
open TimeTravelZF.Inaccessible.Induction.Provenance.Frozen.Registers (Promotion)

open Theory.Compile.TowerReplay (rules)
open TreeScan.Library
open Aux
open Aux.Replay.Numeric.Source.Quote (form addr)
variable {site : Site} {o m : Nat}
/-- A quoted node has the same continuation interface in either catalogue. -/
structure At (scanner : Program 3) (Δ : List (Formula n)) (u : Term n) (site : Site) where
  eq : Proof Δ (.eq (Read.subject u) (code site))
  same : Proof Δ (.eq (val (Encode.env site.gamma)) (Read.context u))
  valid : site.Valid
  child : ∀ {side : Bool} {z : Site}, Reach site [side] z →
    Proof Δ (TreeScan.provesAt scanner (code z) (val (Encode.env z.gamma)))

variable {A₀ B₀ : Aux.F} {t₀ t₁ : Aux.Tree} {Λ : Aux.Ctx}
def cut (at₀ : At scanner Δ u ⟨.cut A₀ t₀ t₁,o,m,Γ⟩) :
    Proof Δ (ruleAt cutRule scanner u) := by
  have ea := Encode.ident (Δ := Δ) (form A₀)
  have shape := Encode.two ea at₀.same (Encode.ident (addr t₀ (A₀ :: Γ)))
    (Encode.ident (addr t₁ (A₀.neg :: Γ)))
  have left := at₀.child (.left .here)
  have right := at₀.child (.right .here)
  exact onCell (at₀.eq.eqTrans shape) (cutIntro
    (TreeScan.transport (.refl _) (Encode.cons ea at₀.same).symmEq left)
    (TreeScan.transport (.refl _) (Encode.cons (Encode.tag 8 ea) at₀.same).symmEq right))

def keep (at₀ : At scanner Δ u ⟨.keep Λ t₀,o,m,Γ⟩) :
    Proof Δ (enabledAt (Read.gate scanner) u) := by
  have ok : (Tree.keep Λ t₀).check o m Γ = true := at₀.valid.2
  simp only [Aux.Tree.check,Bool.and_eq_true,selectable_iff] at ok
  have shape := Encode.one 1 (Encode.ident (Encode.env Λ)) at₀.same (Encode.ident (addr t₀ Λ))
  exact (Read.detect _ _).give (Read.acceptChild (at₀.eq.eqTrans shape)
    (Encode.subset Λ ok.1 at₀.same) (at₀.child (.keep .here)))

def clash (at₀ : At scanner Δ u ⟨.clash A₀,o,m,Γ⟩) :
    Proof Δ (ruleAt clashRule scanner u) := by
  have ok : (Tree.clash A₀).check o m Γ = true := at₀.valid.2
  simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  have ea := Encode.ident (Δ := Δ) (form A₀)
  have both := Proof.conjIntro (Encode.presentAt at₀.same ok.1 ea)
    (Encode.presentAt at₀.same ok.2 (Encode.tag 8 ea))
  exact onCell (at₀.eq.eqTrans (Encode.tip ea at₀.same))
    ((clashTest (clashCell (val (form A₀)) (Read.context u)) (val (form A₀)) (Read.context u) _ _
      (cellArgument _ _ _ _ _ _) (cellContext _ _ _ _ _)).intro (.conjIntro (.refl _) both))

def unpack (at₀ : At scanner Δ u ⟨.unpack A₀ B₀ t₀,o,m,Γ⟩) :
    Proof Δ (ruleAt unpackRule scanner u) := by
  have ok : (Tree.unpack A₀ B₀ t₀).check o m Γ = true := at₀.valid.2
  simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  have ea := Encode.ident (Δ := Δ) (form A₀)
  have eb := Encode.ident (Δ := Δ) (form B₀)
  have key := Encode.join ea eb
  have shape := Encode.one 3 key at₀.same (Encode.ident (addr t₀ (A₀ :: B₀ :: Γ)))
  have left := ea.eqTrans (pairFields.left (val (form A₀)) (val (form B₀))).symmEq
  have right := eb.eqTrans (pairFields.right (val (form A₀)) (val (form B₀))).symmEq
  exact Quoted.unary (at₀.eq.eqTrans shape) (TreeScan.unpackEq _ _) (bothEq _ _)
    (Encode.presentAt at₀.same ok.1 (Encode.tag 9 key))
    (TreeScan.transport (.refl _) (Encode.cons left (Encode.cons right at₀.same)).symmEq
      (at₀.child (.unpack .here)))

def witness (at₀ : At scanner Δ u ⟨.witness A₀ t₀,o,m,Γ⟩) :
    Proof Δ (ruleAt witnessRule scanner u) := by
  have ok : (Tree.witness A₀ t₀).check o m Γ = true := at₀.valid.2
  simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  have ea := Encode.ident (Δ := Δ) (form A₀)
  have shape := Encode.one 6 ea at₀.same (Encode.ident (addr t₀ (A₀ :: Γ.map Aux.F.lift)))
  have tail := (Quoted.shift (Δ := Δ) Γ).symmEq.eqTrans (mapOne (imageP Commute.targetLift) at₀.same)
  let ys : Fin 2 → Term n := Fin.cases (val (form A₀)) (Fin.cases (Read.context u) Fin.elim0)
  have h : Proof Δ (.eq (.app (.proj 0) ys) (val (form A₀))) := .equation (.proj 0 ys)
  have t : Proof Δ (.eq (.app (.proj 1) ys) (Read.context u)) := .equation (.proj 1 ys)
  exact Quoted.unary (at₀.eq.eqTrans shape) (TreeScan.fixedEq 10 h)
    (binaryComp .nodeCode _ _ ys h (unaryComp (imageP Commute.targetLift) _ ys t))
    (Encode.presentAt at₀.same ok.1 (Encode.tag 10 ea))
    (TreeScan.transport (.refl _) (Encode.cons ea tail).symmEq (at₀.child (.obj .here)))

def instanceAt {idx : Nat} (prom : Promotion (rules k.pred) scanner) (at₀ : At scanner Δ u ⟨.instanceAt A₀ idx t₀,o,m,Γ⟩) :
    Proof Δ (ruleAt Inst.rule scanner u) := by
  obtain ⟨⟨pos,rfl⟩,checked⟩ := at₀.valid
  simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at checked
  have ea := Encode.ident (Δ := Δ) (form A₀)
  have eb := (Quoted.instantiate (Δ := Δ) A₀ idx).symmEq
  have yes := Encode.presentAt at₀.same pos eb
  have no := Encode.presentAt at₀.same checked.1.2 (Encode.tag 8 (Encode.tag 10 ea))
  have shape := Encode.one 7 (Encode.join ea (numeralEquation Encode.args idx)) at₀.same
    (Encode.tip eb (Encode.cons (Encode.tag 8 eb) at₀.same))
  have path : Includes clashRule Replace.scanner := logicalClash _
  exact openInstance (at₀.eq.eqTrans shape) (Inst.principalEq _ _ _) (Inst.childEq _ _ _) no yes
    (prom (Theory.Compile.TowerReplay.fromLibrary k.pred (Library.promote (TreeScan.clash path
      (presentTail _ yes) (presentHead _ _)))))

def split (at₀ : At scanner Δ u ⟨.split A₀ B₀ t₀ t₁,o,m,Γ⟩) :
    Proof Δ (ruleAt splitRule scanner u) := by
  have ok := at₀.valid
  simp only [Site.Valid,Aux.Replay.Normal,Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  obtain ⟨⟨ma,mb,rfl,rfl⟩,⟨⟨no,_⟩,_⟩⟩ := ok
  have ea := Encode.ident (Δ := Δ) (form A₀)
  have eb := Encode.ident (Δ := Δ) (form B₀)
  have pairEq := Encode.join ea eb
  have shape := Encode.cell 2 (Encode.tag 4 pairEq) at₀.same
    (Encode.tip ea (Encode.cons (Encode.tag 8 ea) at₀.same))
    (Encode.tip eb (Encode.cons (Encode.tag 8 eb) at₀.same))
  let a := val (n := n) (form A₀)
  let b := val (n := n) (form B₀)
  let g := Read.context u
  let l := clashCell a (deniedCtx a g)
  let r := clashCell b (deniedCtx b g)
  have key := cellArgument (Δ := Δ) (.numeral 2) 4 (pair a b) g l r
  exact onCell (at₀.eq.eqTrans shape)
    ((splitTest (TreeScan.terminal a b g) a b g _ _
      (leftField key) (rightField key) (cellContext _ _ _ _ _)).intro
      (.conjIntro (.refl _) (.conjIntro (Encode.presentAt at₀.same ma ea)
        (.conjIntro (Encode.presentAt at₀.same mb eb)
          (Encode.presentAt at₀.same no (Encode.tag 8 (Encode.tag 9 pairEq)))))))

def dispatch {R : Formula n} (prom : Promotion (rules k.pred) scanner) (at₀ : At scanner Δ u site) (off : Proof Δ (Scan.exhausted scanner u))
    (more : Quoted.remaining site.tree → Proof Δ R) : Proof Δ R := by
  obtain ⟨tree,o,m,Γ⟩ := site
  cases tree
  case cut => exact .absurd (.impElim (.conjLeft (.conjRight off)) (cut at₀))
  case keep => exact .absurd (.impElim (.conjLeft off) (keep at₀))
  case clash => exact .absurd (.impElim (.conjLeft (.conjRight (.conjRight off))) (clash at₀))
  case unpack => exact .absurd (.impElim (.conjLeft (.conjRight (.conjRight (.conjRight off)))) (unpack at₀))
  case split => exact .absurd (.impElim (.conjLeft (.conjRight (.conjRight (.conjRight (.conjRight
    (.conjRight off)))))) (split at₀))
  case witness => exact .absurd (.impElim (.conjLeft (.conjRight (.conjRight (.conjRight
    (.conjRight off))))) (witness at₀))
  case instanceAt => exact .absurd (.impElim (.conjRight (.conjRight (.conjRight (.conjRight
    (.conjRight (.conjRight off)))))) (instanceAt prom at₀))
  case doubleNeg => exact False.elim at₀.valid.1
  all_goals exact more trivial


open TimeTravelZF.Inaccessible.Induction.Transfer
variable {q₀ : Program 3} {book : TimeTravelZF.Inaccessible.Induction.Transfer.Book}

def fromPath (valid : site.Valid)
    (h : Proof Δ (Volume.fromSite site (Read.subject u) (Read.context u)))
    (kids : ∀ {side : Bool} {z : Site}, Reach site [side] z →
      Proof Δ (TreeScan.provesAt scanner (code z) (val (Encode.env z.gamma)))) :
    At scanner Δ u site := by
  have eq := Proof.conjLeft h
  exact ⟨eq, ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjRight h),
    valid,kids⟩

def fixedPath {p : List Bool} {j : Index.Idx} (path : Reach (Index.start j) p site)
    (valid : site.Valid) (h : Proof Δ (Volume.fromSite site (Read.subject u) (Read.context u))) :
    At (Volume.shared book q₀) Δ u site :=
  fromPath valid h (fun edge => Volume.promote book (Index.accept q₀ (path.append edge)))

def newPath {p : List Bool} (path : Reach (Volume.start book) p site)
    (valid : site.Valid) (h : Proof Δ (Volume.fromSite site (Read.subject u) (Read.context u))) :
    At (Volume.shared book q₀) Δ u site :=
  fromPath valid h (fun edge => Volume.accept book (Index.rule q₀) (path.append edge))

def fromTower (prom : Promotion (rules k.pred) scanner) (old : Quoted.At k Δ u site) :
    At scanner Δ u site :=
  ⟨old.eq,old.same,old.valid,fun edge => prom (old.child edge)⟩

end ControllerSite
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
