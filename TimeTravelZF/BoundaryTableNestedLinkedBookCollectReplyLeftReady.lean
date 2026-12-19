import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyLeftMark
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

namespace Left
open Support.Check (rep)

def request (k : Nat) (dst : Row n) (z x : Term n) :=
  let y := rep (Annotation.frame (note z))
  let e := lhs (rhs x)
  issueTravel k dst.log dst.board (Sequence.Journey.addr y (.unary .succ y) (fst (rhs e)) (Seal.Match.pivot e)) .one

def readyAt (k : Nat) (cfg : Header n) (dst : Row n) (z x : Term n) :=
  let ticket := request k dst z x
  commandGuard k cfg dst (Generate.raw ticket) ticket

def payer (z : Term n) := Facts.pt (ProofTree.Context.resume (note z)) .zero
def marker (x : Term n) := fst (rhs (lhs (rhs x)))
def indexAt (x : Term n) := Seal.Match.pivot (lhs (rhs x))
def pastAt (k : Nat) (src : Row n) (x : Term n) :=
  Env.get src.log (Seal.Records.tick (snapshot k src.log src.board) (lhs (rhs x)))

def resolved (k : Nat) (src : Row n) (z x : Term n) :=
  let y := payer z
  let e := lhs (rhs x)
  let s := snapshot k src.log src.board
  let j := indexAt x
  let r := marker x
  let u := pastAt k src x
  travelTicket y (.unary .succ y) r j (physical k src.board y) (physical k src.board r)
    u (physical k u j) (Travel.Agreement.image (Seal.Match.markDot s e) j) .one

def completeAt (k : Nat) (cfg : Header n) (src : Row n) (z x : Term n) :=
  Formula.conj (readyAt k cfg src z x) (.eq (request k src z x) (resolved k src z x))

def prepare
    (safe : Proof Δ (Safe.insertion false cfg.budget (snapshot k dst.log dst.board)
      labels (note z) (refAt (fst z))))
    (point : let v := Annotation.frame (note z)
      Proof Δ (Travel.slot (dots (snapshot k dst.log dst.board)) (rep v)
        (Support.point cfg.budget (rep v) (Exit.key v) .zero)))
    (mark : Proof Δ (markedAt dst.board (rep (Annotation.frame (note z)))))
    (grade : Proof Δ (.eq dst.grade .one))
    (bank : let v := Annotation.frame (note z)
      Proof Δ (Bank.result k cfg.budget dst.log table dst.board log labels tape (size tape)
        (Exit.key v) (bodyOf v) (argsOf v) (ProofTree.Context.resume (note z)) x c)) :
    Proof Δ (completeAt k cfg dst z x) := by
  let t := note z
  let v := Annotation.frame t
  let N := cfg.budget
  have src := Proof.conjRight (Proof.conjRight (Proof.conjRight safe))
  have fact := Proof.conjLeft src
  have fuel : Proof Δ (Internal.lower N (.unary .succ .one)) :=
    extendBound (Proof.conjLeft (Proof.conjRight fact)) (incBound (incBound (fitOfGap (zeroAdd _))))
  have sc := Support.Check.Scope.extract (Proof.conjRight (Proof.conjRight src))
  have frame := ProofTree.Context.branchEnv (Δ := Δ) (Annotation.counter t) v
  have obj := (Proof.conjLeft frame).eqTrans (PairRange.nonempty (Proof.conjLeft sc)).symmEq
  have pt := (Env.readMap obj .zero).eqTrans (Env.first _ _)
  have eq := mapTwo .pairCode (.refl (Exit.key v)) (mapTwo .pairCode (.refl N) (mapOne Lists.indices pt))
  have tag := mapTwo .pairCode (Proof.refl (Δ := Δ) Term.zero) eq
  have read := ((mapTwo Lists.lookup (.refl _) pt).eqTrans point).eqTrans (mapOne .succ tag.symmEq)
  have edge := (mapTwo Lists.member (.refl _) (mapTwo .pairCode pt (mapOne .succ pt))).eqTrans mark
  have checks := guards bank read edge (extendBound fuel (incBound (fitOfGap (zeroAdd .one))))
  have enough := replaceBound (Proof.conjRight (Proof.conjRight (pay (ar := archive k dst.log)
    (k := k) (b := dst.board) (N := N) (key := Exit.key v) read))).symmEq (.refl _) fuel
  have args := mapTwo .pairCode pt.symmEq (mapTwo .pairCode (mapOne .succ pt.symmEq)
    (Proof.refl (pair (fst (rhs (lhs (rhs x)))) (Seal.Match.pivot (lhs (rhs x))))))
  have out := travelEq args (Proof.refl Term.one) checks
  exact .conjIntro (travelOK out checks enough
    (replaceBound grade.symmEq (.refl _) (withinSelf .one))) out

def resolve
    (call : Proof Δ (Call.activeCall k init other rest alternate fallback scanner
      a i table log labels w shelf args vals certs f origin))
    (zero : Proof Δ (.eq (Annotation.left (note (selectedKey args certs f))) .zero))
    (test : Proof Δ (.eq (Service.mode (note (selectedKey args certs f))) (.numeral 3)))
    (history : Proof Δ (Bind.before k (policyAt k init other rest alternate fallback)
      a i table log labels tape args certs f))
    (mark : Proof Δ (reserved (selectedKey args certs f))) :
    let g := SourceBudget.input k a
    let pol := policyAt k init other rest alternate fallback
    Proof Δ (completeAt k (header g) (Batch.Mixed.now k pol g (.unary .succ i))
      (selectedKey args certs f) (ProofTree.Move.proofAt (liveTree k (header g).budget args certs f))) := by
  have result := recover call zero test history
  have ins := Proof.conjLeft call
  have rows := Proof.conjLeft (Proof.conjLeft ins)
  have deny := Proof.conjLeft (Proof.conjRight (Proof.conjRight ins))
  have raw := Nested.denial (Proof.conjLeft (Shelf.select rows deny))
  have data := Proof.conjRight (Proof.conjRight call)
  have pending := Proof.conjLeft (Proof.impElim (Proof.conjLeft (Proof.conjRight data)) zero)
  have link := Proof.conjLeft (Proof.conjLeft pending)
  have routes := Proof.conjRight (Proof.conjRight pending)
  have safe := modeThree (Proof.conjLeft routes) test
  have point := restorePoint raw link safe
  have grade := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight (Proof.conjRight link))))
  exact prepare safe point (restoreMark link mark) grade (.conjRight (.conjRight result))

def ready
    (call : Proof Δ (Call.activeCall k init other rest alternate fallback scanner
      a i table log labels w shelf args vals certs f origin))
    (zero : Proof Δ (.eq (Annotation.left (note (selectedKey args certs f))) .zero))
    (test : Proof Δ (.eq (Service.mode (note (selectedKey args certs f))) (.numeral 3)))
    (history : Proof Δ (Bind.before k (policyAt k init other rest alternate fallback)
      a i table log labels tape args certs f))
    (mark : Proof Δ (reserved (selectedKey args certs f))) :
    let g := SourceBudget.input k a
    let pol := policyAt k init other rest alternate fallback
    Proof Δ (readyAt k (header g) (Batch.Mixed.now k pol g (.unary .succ i))
      (selectedKey args certs f) (ProofTree.Move.proofAt (liveTree k (header g).budget args certs f))) := by
  exact .conjLeft (resolve call zero test history mark)

def readyLaw (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3)
    (a i table log labels tape w shelf args vals certs f origin : Term n) :=
  let pol := policyAt k init other rest alternate fallback
  Formula.imp (Call.activeCall k init other rest alternate fallback scanner
      a i table log labels w shelf args vals certs f origin)
    (.imp (.eq (Annotation.left (note (selectedKey args certs f))) .zero)
      (.imp (.eq (Service.mode (note (selectedKey args certs f))) (.numeral 3))
        (.imp (Bind.before k pol a i table log labels tape args certs f)
          (.imp (reserved (selectedKey args certs f))
            (readyAt k (header (SourceBudget.input k a))
              (Batch.Mixed.now k pol (SourceBudget.input k a) (.unary .succ i))
              (selectedKey args certs f)
              (ProofTree.Move.proofAt (liveTree k (header (SourceBudget.input k a)).budget args certs f)))))))

def readyInPRA (k : Nat) (init : Program 1) (other rest alternate fallback scanner : Program 3) :
    Proof (n := 0) [] (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (readyLaw k init other rest alternate fallback scanner (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) := by
  repeat apply Proof.allIntro
  iterate 5 apply Proof.impIntro
  exact ready (n := 13) (k := k) (init := init) (other := other) (rest := rest) (alternate := alternate)
    (fallback := fallback) (table := .var 10) (log := .var 9) (labels := .var 8) (tape := .var 7)
    (a := .var 12) (i := .var 11) (args := .var 4) (certs := .var 2) (f := .var 1) (w := .var 6) (vals := .var 3) (origin := .var 0) (scanner := scanner) (shelf := .var 5)
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero))))) (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

end Left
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
