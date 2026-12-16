import TimeTravelZF.TripAgreementProofTreeDepthLedgerMinimumProgram

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Ledger
variable {labels next flag mark : Term n}

namespace Minimum

def board (N b out j : Term n) := view out (pageAt N b j)

def toPage (N s x k out j : Term n) :
    Directed s (board N (mid N s x k) out j) where
  edge := by
    intro Γ i l h
    have ins := runSame growIns k (beginIns N s x k)
      (transferSame (prepareDots N s x k) (prepareSame N s x k) h)
    have pre := runSame growLoop j (loopZero N (mid N s x k)) ins
    exact transferSame (s := Birth.roof N (layer N (mid N s x k) j))
      (Archive.points _ _) (Archive.graphEq _ _) (bornSame N .zero pre)

def initialSlot (N x k : Term n) (e : Proof Δ (Travel.slot (dots s) y a)) :
    Proof Δ (Travel.slot (fst (pageAt N (mid N s x k) .zero)) y a) := by
  have pre := (mapTwo Lists.lookup (prepareDots N s x k) (.refl _)).eqTrans e
  have ins := growIns.points k (beginIns N s x k) pre
  have start := (mapTwo Lists.lookup (mapOne .leftCode (mapOne .rightCode
    (loopZero N (mid N s x k)))) (.refl _)).eqTrans ins
  exact Birth.oldSlot N .zero start

def openLink (N s x k : Term n) :
    Archive.Link N s (board N (mid N s x k) (output N s x k) .zero) := by
  intro Γ y t i a c past v f h
  have held := Denials.rebase (Proof.conjLeft h) (initialSlot N x k) (initialSlot N x k)
    (outputPage N x k)
  exact Archive.putBack held (Birth.liveRefl (N := N) (s := layer N (mid N s x k) .zero)
    (t := .zero) (a := a) (.conjLeft held))

def nextSlot (h : Proof Δ (Travel.slot (fst (pageAt N b j)) i a)) :
    Proof Δ (Travel.slot (fst (pageAt N b (.unary .succ j))) i a) :=
  Birth.oldSlot N .zero ((mapTwo Lists.lookup
    (mapOne .leftCode (mapOne .rightCode (loopNext N b j))) (.refl _)).eqTrans h)

def nextLink (N b out j : Term n) :
    Archive.Link N (board N b out j) (board N b out (.unary .succ j)) := by
  intro Γ y t i a c past v f h
  have held := Denials.rebase (Archive.takeOut h) nextSlot nextSlot (fun e => e)
  exact Archive.putBack held (Birth.liveRefl (N := N) (s := layer N b (.unary .succ j))
    (t := .zero) (a := a) (.conjLeft held))

def nextDirected (N b out j : Term n) :
    Directed (board N b out j) (board N b out (.unary .succ j)) where
  edge := by
    intro Γ i l h
    have prior : Proof Γ (boundedSame (Birth.roof N (layer N b j)) i l) :=
      transferSame (Archive.points out (pageAt N b j)).symmEq
        (Archive.graphEq out (pageAt N b j)).symmEq h
    have now := moveSame (loopNext N b j) prior
    exact transferSame (s := Birth.roof N (layer N b (.unary .succ j)))
      (Archive.points _ _) (Archive.graphEq _ _) (bornSame N .zero now)

theorem riseBoard (N b out j : Term n) :
    rise (board N b out j) = board (rise N) (rise b) (rise out) (rise j) := by
  simp only [board,pageAt,snd,Birth.roof,Birth.born,layer,loop,rise,
    view,fst,pair,Term.rename_ternary,Term.rename_binary,Term.rename_unary,Term.rename_zero]

def openPage (x k : Term n) (h : Proof Δ (Context.checks N p s log y ctx xs cs)) :
    Proof Δ (Context.checks N p (board N (mid N s x k) (output N s x k) .zero) log y ctx xs cs) := by
  refine Move.keep ?_ ?_ ?_ h
  · rw [riseBoard,Cert.riseMid,Cert.riseOutput]
    rw [show rise (Term.zero (n := n)) = Term.zero by simp only [rise,Term.rename_zero]]
    exact openLink _ _ _ _
  all_goals simp only [riseBoard,Cert.riseMid]; exact toPage _ _ _ _ _ _

def nextPage (h : Proof Δ (Context.checks N p (board N b s j) log y ctx xs cs)) :
    Proof Δ (Context.checks N p (board N b s (.unary .succ j)) log y ctx xs cs) := by
  have step {m : Nat} (x : Term m) : rise (.unary .succ x) = Term.unary .succ (rise x) := by
    simp only [rise,Term.rename_unary]
  refine Move.keep ?_ ?_ ?_ h
  · simp only [riseBoard,step]; exact nextLink _ _ _ _
  all_goals simp only [riseBoard,step]; exact nextDirected _ _ _ _

def livePage (N x k out j : Term n) (old : Proof Δ (Store.live s w)) :
    Proof Δ (Store.live (board N (mid N s x k) out j) w) := by
  refine Inputs.build (.refl _) (.refl _) (.impIntro ?_)
  let a := Env.obj w
  let u := board N (mid N s x k) out j
  let i := Inputs.witness (Inputs.inspect (Rows.test false)) (size a)
    (bundle (Rows.positions u .zero .zero .zero) a a a)
  exact Rows.encode ((toPage N s x k out j).symmetric.edge
    (Rows.recovered (PRA.under (inRange a i) old) assumeEq))
end Minimum

end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
