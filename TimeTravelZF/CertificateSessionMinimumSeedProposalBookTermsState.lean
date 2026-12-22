import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentRoute
import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentRows
import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentCost
import TimeTravelZF.CertificateSessionMinimumBodyTerms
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

/-- A traversal over a signed term keeps the original value compiler
allowance B, remaining allowance r, and result slot j (zero or one). -/
def frame (t f k B r j g : Term n) :=
  cons t (cons f (cons k (cons B (cons r (cons j g)))))
def term (s : Term n) := TupleCode.first s
def flag (s : Term n) := TupleCode.first (rest s)
def width (s : Term n) := TupleCode.first (rest (rest s))
def budget (s : Term n) := TupleCode.first (rest (rest (rest s)))
def rem (s : Term n) := TupleCode.first (rest (rest (rest (rest s))))
def slot (s : Term n) := TupleCode.first (rest (rest (rest (rest (rest s)))))
def base (s : Term n) := rest (rest (rest (rest (rest (rest s)))))
def offset (B r : Term n) := plus (.numeral 2) (.binary .sub B r)
def rep (t j : Term n) :=
  tagTerm 10 (targetJoin (joinCode 5 t .zero) (.unary AuxCode.same (pair (.unary .succ j) .zero)))
def source (t B r j : Term n) :=
  let p := BodyInduction.entry BodyInduction.termStep t r B
  choose j (fst p) (snd p)
def graph (t B r j : Term n) := TreeScan.rendered (source t B r j)
def context (t f B r j g : Term n) :=
  let a := graph t B r j
  let b := rep t j
  cons (choose f a b) (cons (deny (choose f b a)) g)
def ctx (s : Term n) := context (term s) (flag s) (budget s) (rem s) (slot s) (base s)
def argTest : Program 2 :=
  Test.code (present (snd (.var 1)) (rep (tagTerm 0 (.var (n := 2) 0)) (plus (.var 0) (fst (.var 1)))))
def args (k d g : Term n) := Prefix.below argTest k (pair d g)
def dataAt (t k B r j g : Term n) :=
  Formula.conj (Bounds.inTerm k t) (.conj (Internal.lower r (BodyInduction.twice t)) (.conj (Internal.lower B r)
    (.conj (Internal.lower .one j) (.conj (NumberLift.canonical g) (args k (offset B r) g)))))
def data (s : Term n) := dataAt (term s) (width s) (budget s) (rem s) (slot s) (base s)
def validAt (P : Program 2) (z g v : Term n) :=
  Formula.conj (TreeSyntax.ok v) (Opening.good P z g (Evaluation.lower v))
def valid (P : Program 2) (z s v : Term n) := validAt P z (ctx s) v

def next (s : Term n) := frame (arg s) (flag s) (width s) (budget s)
  (.unary .pred (rem s)) .zero (AddressCode.liftO (base s))
def fork (s t j : Term n) := frame t (flag s) (width s) (budget s)
  (minusTwo (rem s)) j (AddressCode.liftO (AddressCode.liftO (base s)))
def left (s : Term n) := fork s (Descend.lhs s) .one
def right (s : Term n) := fork s (Descend.rhs s) .zero
def seed (t f k j g : Term n) := frame t f k (BodyInduction.twice t) (BodyInduction.twice t) j g

theorem dataFree (s : Term n) : QuantifierFree (data s) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .falsum | exact .eq _ _
theorem validFree (P : Program 2) (z s v : Term n) : QuantifierFree (valid P z s v) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .falsum | exact .eq _ _

theorem dataSub (s : Term n) (σ : Fin n → Term m) :
    (data s).subst σ = data (s.subst σ) := by
  simp only [data,dataAt,term,width,budget,rem,slot,base,TupleCode.first,rest,Bounds.inTerm,
    Bounds.valid,Bounds.fitsWidth,Script.Scan.scopeValue,nonzeroTerm,Formula.neg,Internal.lower,
    BodyInduction.twice,NumberLift.canonical,Opening.C,Evaluation.raw,AddressCode.pack,args,Prefix.below,
    Prefix.holds,offset,plus,pair,Formula.subst,Term.subst_ternary,Term.subst_unary,
    Term.subst_binary,Term.subst_zero,Term.subst_one,numberSubst]

theorem validSub (P : Program 2) (z s v : Term n) (σ : Fin n → Term m) :
    (valid P z s v).subst σ = valid P (z.subst σ) (s.subst σ) (v.subst σ) := by
  simp only [valid,validAt,ctx,context,term,flag,budget,rem,slot,base,TupleCode.first,rest,
    graph,source,TreeScan.rendered,BodyInduction.entry,rep,targetJoin,joinCode,tagTerm,
    Traversal.choose,deny,cons,pair,fst,snd,TreeSyntax.ok,Verify.Grammar.valid,Opening.good,
    nonzeroTerm,Formula.neg,TreeScan.ctx,TreeScan.fields,Script.Scan.hd,Opening.C,Evaluation.raw,
    Evaluation.lower,AddressCode.pack,Route.holds,Formula.subst,Term.subst_ternary,Term.subst_binary,
    Term.subst_unary,Term.subst_one,Term.subst_zero,numberSubst]

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
