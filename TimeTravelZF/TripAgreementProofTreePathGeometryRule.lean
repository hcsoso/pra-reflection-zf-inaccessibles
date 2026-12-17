import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealGeometryReceive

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
namespace Path
open PairRange
namespace GeometryCopy
open Cert (sent)
open Cert.Vault.Special
open Annotation (origin)
open Depth.Ledger
variable {key H out labels : Term n}

open Lowering Exit Reindex Placement Funding
open Annotation (keyDot markDot keyData markData counter)

/-- The same path program is checked against the ledger and the atomic
safety test so that copying uses the actual shape of each bank token. -/
def authorized (N p s key t : Term n) :=
  Formula.conj (Copy.authorized N p s key t)
    (.conj (Depth.Color.Checked.state s) (Depth.Color.coherent (Mixed.boardFor s t)))

def sourceOk (labels s c : Term n) :=
  Formula.conj (TreeCheck.ok labels s c) (.conj (Depth.Inspect.ok s c) (Seal.Geometry.ok labels s c))

def certified (labels s t c out : Term n) :=
  Formula.imp (sourceOk labels s c) (Seal.Geometry.ok labels (Mixed.boardFor s t) out)

def changeOutput (e : Proof Δ (.eq a out)) (h : Proof Δ (certified labels s t c out)) :
    Proof Δ (certified labels s t c a) :=
  .impIntro ((mapTwo (paramCourse Seal.Geometry.step) (PRA.under _ e) (.refl _)).eqTrans
    (.impElim (PRA.under _ h) (branchAssumption _)))

def rule (labels H d i N p s log key t v f x c h m y g out : Term n) :=
  Formula.imp (allowed H d i c) (.imp (authorized N p s key t)
    (.imp (invariantAt N p s log key t h v m y f g x c) (certified labels s t c out)))

def vals (labels H d i N p s log key t v f x c h m y g out : Term n) : Fin 19 → Term n :=
  Fin.cases labels (Fin.cases H (Fin.cases d (Fin.cases i (Fin.cases N (Fin.cases p (Fin.cases s (Fin.cases log (Fin.cases key (Fin.cases t (Fin.cases v (Fin.cases f (Fin.cases x (Fin.cases c (Fin.cases h (Fin.cases m (Fin.cases y (Fin.cases g (Fin.cases out Fin.elim0))))))))))))))))))
def schema : Formula 19 := rule (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 12) (.var 13) (.var 14) (.var 15) (.var 16) (.var 17) (.var 18)

theorem free : QuantifierFree schema := by
  refine .imp (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))) (.imp ?_
    (.imp (freeInvariant _ _ _ _ _ _ _ _ _ _ _ _ _ _) (.imp (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))) (.eq _ _))))
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .falsum | exact .eq _ _

set_option maxHeartbeats 2400000 in
theorem inst (labels H d i N p s log key t v f x c h m y g out : Term n) :
    schema.subst (vals labels H d i N p s log key t v f x c h m y g out) = rule labels H d i N p s log key t v f x c h m y g out := by
  simp only [schema,rule,allowed,Path.limit,Path.depth,authorized,Copy.authorized,Mixed.useAt,nonzeroTerm,Formula.neg,
    Denials.record,Denials.live,Denials.held,Travel.slot,tableAt,compiledTable,part,tailAt,entries,
    drop,cat,Internal.lower,required,cost,Funding.reserve,plus,Funding.depth,demand,summary,width,dots,same,
    graph,Travel.stamp,credit,history,snoc,size,push,keyDot,markDot,origin,keyData,markData,Annotation.page,
    Annotation.pivot,counter,Annotation.left,invariantAt,walk,valid,child,ProofTree.stamp,Cert.header,pointer,
    details,node,value,config,Env.obj,ObjectWalk.Nested.route,ObjectWalk.Nested.ready,
    ObjectWalk.Nested.rows,Rows.positions,Inputs.aligned,Inputs.passes,bad,bundle,ObjectWalk.Joint.valid,
    ObjectWalk.Joint.inScope,ObjectWalk.Joint.mask,ObjectWalk.Joint.probe,ObjectWalk.Joint.dots2,
    ObjectWalk.Joint.edges,mapped,ObjectWalk.compare,ObjectWalk.check,ObjectWalk.addr,ObjectWalk.world,
    Denials.rank,compatible,Links.shape,Cert.Vault.Correspondence.agreement,Library.Partial.Walk.code,
    Env.nums,certified,sourceOk,Depth.Inspect.ok,Depth.Inspect.value,Seal.Geometry.ok,Seal.Geometry.value,TreeCheck.ok,TreeCheck.value,Depth.Color.Checked.state,
    Depth.Color.Checked.diagonal,Depth.Color.Boards.valid,Depth.Color.Boards.board,
    Depth.Color.Boards.archive,Depth.Color.Picture.all,Depth.Color.coherent,Depth.Color.valid,
    Entries.allAt,count,Mixed.boardFor,Travel.result,Travel.fields,lhs,rhs,hd,tl,pair,fst,snd,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_ternary,Term.subst_zero,Term.subst_one,
    Term.numeral,Term.subst]
  all_goals rfl
end GeometryCopy
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
