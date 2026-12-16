import TimeTravelZF.TripAgreementProofTreeInvariant
import TimeTravelZF.TripAgreementProofTreeDepthInspectRules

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
namespace Copy
open Cert (sent)
open Cert.Vault.Special
open Annotation (origin)
variable {key H out : Term n}

open Lowering Exit Reindex Placement Funding
open Annotation (keyDot markDot keyData markData counter)

/-- The physical payload of a ticket is determined by its annotation.
It need not occupy an extra slot in the induction test. -/
def authorized (N p s key t : Term n) :=
  Mixed.useAt N p s (keyDot t) (markDot t) (origin t) (keyData t) (markData t)
    (Annotation.page t) (Annotation.pivot t) (counter t) key (Annotation.left t)

def ticket (ok : Proof Δ (authorized N p s key t)) :
    Proof Δ (Mixed.ticket N p s key (Mixed.payload t) t) := .conjIntro (.refl _) ok

def conclusion (N p s log t v f x out : Term n) :=
  valid N p (Mixed.boardFor s t) log v f (sent (origin t) x) out

/-- Ordinary validity is unconditional. The second conjunct states
that the same physical copy also transports the optional inspection. -/
def certified (N p s log t v f x c out : Term n) :=
  Formula.conj (conclusion N p s log t v f x out)
    (.imp (Depth.Inspect.ok s c) (Depth.Inspect.ok (Mixed.boardFor s t) out))

def changeOutput (e : Proof Δ (.eq a out))
    (h : Proof Δ (certified N p s log t v f x c out)) :
    Proof Δ (certified N p s log t v f x c a) :=
  .conjIntro (changeCert e (.conjLeft h)) (.impIntro
    ((mapTwo (paramCourse Depth.Inspect.step) (PRA.under _ e) (.refl _)).eqTrans
      (.impElim (PRA.under _ (.conjRight h)) assumeEq)))

def rule (H d i N p s log key t v f x c h m y g out : Term n) :=
  Formula.imp (allowed H d i c) (.imp (authorized N p s key t)
    (.imp (invariantAt N p s log key t h v m y f g x c) (certified N p s log t v f x c out)))

def vals (H d i N p s log key t v f x c h m y g out : Term n) : Fin 18 → Term n :=
  Fin.cases H (Fin.cases d (Fin.cases i (Fin.cases N (Fin.cases p (Fin.cases s (Fin.cases log (Fin.cases key (Fin.cases t (Fin.cases v (Fin.cases f (Fin.cases x (Fin.cases c (Fin.cases h (Fin.cases m (Fin.cases y (Fin.cases g (Fin.cases out Fin.elim0)))))))))))))))))
def schema : Formula 18 := rule (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 12) (.var 13) (.var 14) (.var 15) (.var 16) (.var 17)

theorem free : QuantifierFree schema := by
  refine .imp (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))) (.imp ?_
    (.imp (freeInvariant _ _ _ _ _ _ _ _ _ _ _ _ _ _) (.conj (.conj (.eq _ _) (.eq _ _)) (.imp (.eq _ _) (.eq _ _)))))
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .falsum | exact .eq _ _

set_option maxHeartbeats 2400000 in
theorem inst (H d i N p s log key t v f x c h m y g out : Term n) :
    schema.subst (vals H d i N p s log key t v f x c h m y g out) = rule H d i N p s log key t v f x c h m y g out := by
  simp only [schema,rule,allowed,Path.limit,Path.depth,authorized,Mixed.useAt,nonzeroTerm,Formula.neg,
    Denials.record,Denials.live,Denials.held,Travel.slot,tableAt,compiledTable,part,tailAt,entries,
    drop,cat,Internal.lower,required,cost,Funding.reserve,plus,Funding.depth,demand,summary,width,dots,same,
    graph,Travel.stamp,credit,history,snoc,size,push,keyDot,markDot,origin,keyData,markData,Annotation.page,
    Annotation.pivot,counter,Annotation.left,invariantAt,walk,valid,child,ProofTree.stamp,Cert.header,pointer,
    details,node,value,config,Env.obj,ObjectWalk.Nested.route,ObjectWalk.Nested.ready,
    ObjectWalk.Nested.rows,Rows.positions,Inputs.aligned,Inputs.passes,bad,bundle,ObjectWalk.Joint.valid,
    ObjectWalk.Joint.inScope,ObjectWalk.Joint.mask,ObjectWalk.Joint.probe,ObjectWalk.Joint.dots2,
    ObjectWalk.Joint.edges,mapped,ObjectWalk.compare,ObjectWalk.check,ObjectWalk.addr,ObjectWalk.world,
    Denials.rank,compatible,Links.shape,Cert.Vault.Correspondence.agreement,Library.Partial.Walk.code,
    Env.nums,certified,Depth.Inspect.ok,Depth.Inspect.value,conclusion,Mixed.boardFor,Travel.result,Travel.fields,sent,lhs,rhs,hd,tl,pair,fst,snd,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_ternary,Term.subst_zero,Term.subst_one,
    Term.numeral,Term.subst]
  rfl
end Copy
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
