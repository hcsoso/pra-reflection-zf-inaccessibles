import TimeTravelZF.TripAgreementProofTreePathAssembly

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

open Annotation
open Cert (sent)
open Track.Batch (noteAt refAt images packet)

def changeCert (e : Proof Δ (.eq k c)) (h : Proof Δ (valid N p s log y f x c)) :
    Proof Δ (valid N p s log y f x k) := by
  have kids := mapOne .rightCode (mapOne .pred e)
  have info := mapOne .rightCode (mapOne .rightCode (mapOne .rightCode
    (mapOne .leftCode (mapOne .pred e))))
  have stampEq := mapTwo .nodeCode
    (mapTwo .pairCode (.refl f) (mapTwo .pairCode (.refl x) (mapTwo .pairCode (.refl y) info)))
    (mapTwo .pairCode (mapOne .leftCode kids) (mapOne .rightCode kids))
  exact .conjIntro (e.eqTrans ((Proof.conjLeft h).eqTrans stampEq.symmEq))
    ((mapTwo (paramCourse step) e (.refl _)).eqTrans (.conjRight h))

def args (t v f x c a b : Term n) : Fin 7 → Term n :=
  Fin.cases t (Fin.cases v (Fin.cases f (Fin.cases x (Fin.cases c
    (Fin.cases a (Fin.cases b Fin.elim0))))))

def template : Term 7 := outputNode (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)

set_option maxHeartbeats 1200000 in
def outputEq (t v f x c a b : Term n) :
    Proof Δ (.eq (.app (Test.term template) (args t v f x c a b)) (outputNode t v f x c a b)) := by
  have eq := Test.termEq (Δ := Δ) (args t v f x c a b) template
  refine eq.eqTrans ?_
  simp only [template,outputNode,node,header,sent,shiftedPacket,pointer,details,
    packet,noteAt,refAt,images,shift,moved,Annotation.encode,keyDot,markDot,origin,keyData,markData,
    Annotation.page,Annotation.pivot,counter,Annotation.left,Annotation.frame,Annotation.deps,
    copy,cap,credit,width,size,plus,hd,fst,snd,pair,Term.subst_binary,Term.subst_unary,Term.subst]
  exact .refl _

def deliverEq (e : Proof Δ (.eq q (pack t v f x c h m y g)))
    (kids : Proof Δ (children f a b u w)) :
    Proof Δ (.eq (.ternary assemble q a b) (outputNode t v f x c u w)) := by
  have L := Annotation.head e
  have R := Annotation.tail e
  have F := Annotation.head (Annotation.head R)
  have gapEq (j : Nat) : Proof Δ (.eq (gap (label q) j) (gap f j)) := by
    have tag := mapOne .leftCode (mapOne .pred F)
    exact mapTwo .add (mapTwo .sub tag (.refl _)) (mapTwo .sub (.refl _) tag)
  have A := mapThree .ifZero (gapEq 9) (.refl a)
    (mapThree .ifZero (gapEq 10) (.refl a) (mapThree .ifZero (gapEq 11) (.refl a) (.refl .zero)))
  have B := mapThree .ifZero (gapEq 9) (.refl b) (.refl .zero)
  have start := assembleEq q a b (.conjIntro (A.eqTrans (.conjLeft kids)) (B.eqTrans (.conjRight kids)))
  refine start.eqTrans ?_
  refine Proof.eqTrans ?_ (outputEq t v f x c u w)
  refine Proof.replaceArgs (f := Test.term template) (xs := args (note q) (target q) (label q)
    (payload q) (cert q) u w) (outputEq _ _ _ _ _ _ _).symmEq ?_
  intro i
  refine Fin.cases (Annotation.head L) (fun j => ?_) i
  refine Fin.cases (Annotation.tail L) (fun k => ?_) j
  refine Fin.cases F (fun l => ?_) k
  refine Fin.cases (Annotation.tail (Annotation.head R)) (fun r => ?_) l
  refine Fin.cases (Annotation.head (Annotation.tail R)) (fun z => ?_) r
  exact Fin.cases (.refl u) (fun i => Fin.cases (.refl w) (fun j => Fin.elim0 j) i) z

def deliver (e : Proof Δ (.eq q (pack t v f x c h m y g)))
    (kids : Proof Δ (children f a b u w))
    (ok : Proof Δ (valid N p s log v f (sent (origin t) x) (outputNode t v f x c u w))) :
    Proof Δ (valid N p s log v f (sent (origin t) x) (.ternary assemble q a b)) :=
  changeCert (deliverEq e kids) ok
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
