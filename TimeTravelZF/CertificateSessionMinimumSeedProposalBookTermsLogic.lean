import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsVars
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

open Opening (R C)
def fact (P : Program 2) (z g a t : Term n) := proofAt P z (cons (deny a) g) t
def live (a g : Term n) := present (C g) (R a)
def positive (a g : Term n) := clashTree a (cons (deny a) g)
def negative (a g : Term n) :=
  let s := cons (deny (deny a)) g
  doubleTree a s (clashTree a (cons a s))
def combine (a b g l r : Term n) :=
  let c := deny (targetJoin a b)
  let s := cons c g
  Descend.fork a b s (keepTree (cons (deny a) g) (cons (deny a) s) l)
    (keepTree (cons (deny b) g) (cons (deny b) s) r)

def exactLive (cg : Proof Δ (canonical g)) (ha : Proof Δ (NumberLift.fixed a))
    (m : Proof Δ (present g a)) : Proof Δ (live a g) :=
  memTransport cg ha m
def oneLive (a g : Term n) : Proof Δ (live a (cons a g)) :=
  memTransport (Opening.push _ _) (.refl _) (presentHead _ _)
def moreLive (b : Term n) (h : Proof Δ (live a g)) : Proof Δ (live a (cons b g)) :=
  memTransport (Opening.push _ _) (.refl _) (presentTail _ h)
def unneg (h : Proof Δ (live (deny a) g)) : Proof Δ (present (C g) (deny (R a))) :=
  memTransport (.refl _) (denyEq _).symmEq h

include S in
def affirm (z : Term n) (h : Proof Δ (live a g)) :
    Proof Δ (fact P z g a (positive a g)) :=
  Descent.clash S (moreLive _ h) (unneg (oneLive _ _))

include S in
def dissent (z : Term n) (h : Proof Δ (live (deny a) g)) :
    Proof Δ (fact P z g (deny a) (negative a g)) :=
  Descent.double S
    (memTransport (.refl _) (tagMap 8 (denyEq _).symmEq) (unneg (oneLive _ _)))
    (Descent.clash S (oneLive _ _) (unneg (moreLive _ (moreLive _ h))))

include S in
def join (l : Proof Δ (fact P z g a v)) (r : Proof Δ (fact P z g b w)) :
    Proof Δ (fact P z g (targetJoin a b) (combine a b g v w)) :=
  Descent.fork S
    (memTransport (.refl _) (tagMap 8 (Opening.both _ _).symmEq) (unneg (oneLive _ _)))
    (Descent.keep S (Opening.Specialize.skip _ _ _) l)
    (Descent.keep S (Opening.Specialize.skip _ _ _) r)

include S in
def finish (book : Proof Δ (proofAt P z (cons a g) v)) (arg : Proof Δ (fact P z g a w)) :
    Proof Δ (proofAt P z g (cutTree a g v w)) :=
  Descent.cut S book arg

def triple (a b c g v : Term n) :=
  cutTree (targetJoin (targetJoin a b) (deny c)) g v
    (combine (targetJoin a b) (deny c) g (combine a b g (positive a g) (positive b g)) (negative c g))

include S in
def resolve (book : Proof Δ (proofAt P z (cons (targetJoin (targetJoin a b) (deny c)) g) v))
    (ha : Proof Δ (live a g)) (hb : Proof Δ (live b g)) (hc : Proof Δ (live (deny c) g)) :
    Proof Δ (proofAt P z g (triple a b c g v)) :=
  finish S book (join S (join S (affirm S z ha) (affirm S z hb)) (dissent S z hc))

def seq (a b g : Term n) := cons a (cons (deny b) g)
def seqOk (cg : Proof Δ (canonical g)) (fa : Proof Δ (NumberLift.fixed a))
    (fb : Proof Δ (NumberLift.fixed b)) : Proof Δ (canonical (seq a b g)) :=
  NumberLift.pairCtx fa (NumberLift.pairCtx (NumberLift.neg fb) cg)

def variableAt (flag : Bool) (t x y g : Term n) :=
  let e := Term.unary AuxCode.same (pair x y)
  let a := if flag then rep t x else e
  let b := if flag then e else rep t x
  let h := seq a b g
  triple (rep t y) a b h (varTree flag t x y h)

include S T in
def variableUse (L : Library P) (flag : Bool) (x z : Term n) (cg : Proof Δ (canonical g))
    (ht : Proof Δ (NumberLift.term t)) (mem : Proof Δ (present g (rep t y))) :
    let e := Term.unary AuxCode.same (pair x y)
    let a := if flag then rep t x else e
    let b := if flag then e else rep t x
    Proof Δ (proofAt P z (seq a b g) (variableAt flag t x y g)) := by
  have l := exactLive cg (repFixed ht y) mem
  have s := NumberLift.atom (Δ := Δ) x y
  cases flag
  · exact resolve S (varProof S T L false x y z (seqOk cg s (repFixed ht x)) ht)
      (moreLive _ (moreLive _ l)) (oneLive _ _) (moreLive _ (oneLive _ _))
  · exact resolve S (varProof S T L true x y z (seqOk cg (repFixed ht x) s) ht)
      (moreLive _ (moreLive _ l)) (oneLive _ _) (moreLive _ (oneLive _ _))

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
