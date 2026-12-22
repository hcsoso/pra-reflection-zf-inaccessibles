import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsSplit
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan
open TreeScan.Travel (fst snd pair plus)
open TreeScan.Travel.Agreement hiding project
open TreeScan.Travel.Inputs
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
open TupleCode (first rest)
open Uniform.Fields.SeedScanner.Sequence (headEq restEq)
open Script.Scan (nonzeroTerm liveEq needLive)
open Descend (arg deny)
open Traversal (choose)
open BodyInduction (twice minusTwo)
open ArityProgram (termArity)
variable {n m : Nat} {Δ : List (Formula n)}
variable {x y z a b c d e i f k s l t h j w u v g r B : Term n} {P : Program 2}
set_option maxRecDepth 7500
set_option maxHeartbeats 650000
set_option pp.maxSteps 140
attribute [local irreducible] Arithmetic.Certificate.program
open Inaccessible.Induction.Transfer (Book variableRead variableGive)
open Inaccessible.Induction.Transfer.Index (Idx entry)
open Opening.Specialize (Support numberStep objectStep applyTree start beginBook)
open TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related.Instantiation (concrete)
open Aux Aux.Replay
open NumberLift (canonical)
open Shape (Arg wrap allowed goalCode code realize trivialEnv recipe chain derive zeroRead repAt)
open Elevate (tagMap joinMap)
open Aux.Rows (represents)
variable (S : Opening.Supports .number P NumberLift.check) (T : Support P concrete)

def binaryDispatch (s v w : Term n) :=
  choose (.binary .sub (kind s) (.numeral 3)) (binaryNode 3 s v w) (binaryNode 4 s v w)

def machine : Machine where
  varStep := varNode (.var 0)
  zeroStep := zeroNode (.var 0)
  succStep := unaryNode (.var 0) (.var 1)
  binaryStep := binaryDispatch (.var 0) (.var 1) (.var 2)

theorem graphSub (σ : Fin n → Term m) (t B r j : Term n) :
    (graph t B r j).subst σ = graph (t.subst σ) (B.subst σ) (r.subst σ) (j.subst σ) := by
  simp only [graph,source,TreeScan.rendered,BodyInduction.entry,Traversal.choose,pair,fst,snd,Term.subst_binary,Term.subst_unary,Term.subst_ternary]

theorem varNodeSub (σ : Fin n → Term m) (s : Term n) :
    (varNode s).subst σ = varNode (s.subst σ) := by
  simp only [varNode,choice,variableAtSub,original,offset,plus,arg,tagTerm,budget,rem,flag,slot,base,TupleCode.first,rest,Traversal.choose,Term.subst_unary,Term.subst_ternary,Term.subst_binary,numberSubst]

theorem zeroNodeSub (σ : Fin n → Term m) (s : Term n) :
    (zeroNode s).subst σ = zeroNode (s.subst σ) := by
  simp only [zeroNode,choice,emptyAtSub,flag,slot,base,TupleCode.first,rest,Traversal.choose,Term.subst_unary,Term.subst_ternary]

theorem unaryNodeSub (σ : Fin n → Term m) (s v : Term n) :
    (unaryNode s v).subst σ = unaryNode (s.subst σ) (v.subst σ) := by
  simp only [unaryNode,succReadTreeSub,succGiveTreeSub,unaryGraph,graphSub,arg,budget,rem,flag,slot,base,TupleCode.first,rest,Traversal.choose,Term.subst_unary,Term.subst_ternary,Term.subst_zero]

theorem binaryNodeSub (σ : Fin n → Term m) (k : Nat) (s v w : Term n) :
    (binaryNode k s v w).subst σ = binaryNode k (s.subst σ) (v.subst σ) (w.subst σ) := by
  simp only [binaryNode,binaryReadTreeSub,binaryGiveTreeSub,firstGraph,secondGraph,graphSub,arg,Descend.lhs,Descend.rhs,budget,rem,minusTwo,flag,slot,base,TupleCode.first,rest,Traversal.choose,Term.subst_unary,Term.subst_ternary,Term.subst_zero,Term.subst_binary,numberSubst,Term.subst_one]

theorem binaryDispatchSub (σ : Fin n → Term m) (s v w : Term n) :
    (binaryDispatch s v w).subst σ = binaryDispatch (s.subst σ) (v.subst σ) (w.subst σ) := by
  simp only [binaryDispatch,kind,TupleCode.first,Traversal.choose,binaryNodeSub,Term.subst_unary,Term.subst_binary,Term.subst_ternary,numberSubst]

def dispatchEq {k : Nat} (lo : 3 ≤ k) (hi : k < 5) (t : Proof Δ (tag s k)) (v w : Term n) :
    Proof Δ (.eq (binaryDispatch s v w) (binaryNode k s v w)) := by
  have e := (mapTwo .sub t (.refl (.numeral 3))).eqTrans (BodyInduction.difference k 3)
  refine (mapThree .ifZero e (.refl _) (.refl _)).eqTrans ?_
  match k with
  | 3 => exact zeroBranch _ _
  | 4 => exact succBranch _ _ _
  | 0 | 1 | 2 | _+5 => omega

include S T in
def casesFor (L : Library P) : Cases P machine where
  variableCase := by
    intro n Δ s z h t
    change Proof Δ (valid P z s ((varNode (.var 0)).subst (Scan.inputs s .zero .zero)))
    rw [varNodeSub]
    exact varCase S T L z h t
  zeroCase := by
    intro n Δ s z h t
    change Proof Δ (valid P z s ((zeroNode (.var 0)).subst (Scan.inputs s .zero .zero)))
    rw [zeroNodeSub]
    exact zeroCase S T L z h t
  succ := by
    intro n Δ s z v h t p
    change Proof Δ (valid P z s ((unaryNode (.var 0) (.var 1)).subst (Scan.inputs s v .zero)))
    rw [unaryNodeSub]
    exact unaryCase S T L h t p
  binary := by
    intro n k Δ s z v w lo hi h t l r
    change Proof Δ (valid P z s ((binaryDispatch (.var 0) (.var 1) (.var 2)).subst (Scan.inputs s v w)))
    rw [binaryDispatchSub]
    exact proofMap (.refl _) (dispatchEq lo hi t v w) (binaryCase S T L lo hi h t l r)

include S T in
def comparison (L : Library P) (z f : Term n)
    (ht : Proof Δ (Bounds.inTerm k t)) (hj : Proof Δ (Internal.lower .one j))
    (can : Proof Δ (NumberLift.canonical g)) (rows : Proof Δ (args k (.numeral 2) g)) :
    Proof Δ (proofAt P z (context t f (BodyInduction.twice t) (BodyInduction.twice t) j g)
      (run machine t f k j g)) :=
  prove (casesFor S T L) z f ht hj can rows

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
