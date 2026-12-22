import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsLeaves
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

theorem varTreeSub (σ : Fin n → Term m) (b : Bool) (t x y g : Term n) :
    (varTree b t x y g).subst σ = varTree b (t.subst σ) (x.subst σ) (y.subst σ) (g.subst σ) :=
  buildSub σ _ _ _ _

theorem emptyTreeSub (σ : Fin n → Term m) (b : Bool) (x g : Term n) :
    (emptyTree b x g).subst σ = emptyTree b (x.subst σ) (g.subst σ) :=
  recipeSub σ _ _ _ _

theorem repSub (σ : Fin n → Term m) (t j : Term n) :
    (rep t j).subst σ = rep (t.subst σ) (j.subst σ) := by
  simp only [rep,targetJoin,joinCode,tagTerm,pair,Term.subst_binary,Term.subst_unary,Term.subst_zero,numberSubst]

theorem vacantSub (σ : Fin n → Term m) (x : Term n) :
    (vacantAt x).subst σ = vacantAt (x.subst σ) := by
  simp only [vacantAt,Shape.firstSlot,codeSub,pushSub,trivialSub,numeralSub]

theorem keepSub (σ : Fin n → Term m) (a g l : Term n) :
    (keepTree a g l).subst σ = keepTree (a.subst σ) (g.subst σ) (l.subst σ) := by
  simp only [keepTree,AddressCode.one,AddressCode.cell,AddressCode.label,
    AddressCode.pair,AddressCode.pack,AddressCode.app,AddressCode.nil,Term.subst_binary,Term.subst_zero,numberSubst]

theorem cutSub (σ : Fin n → Term m) (a g l r : Term n) :
    (cutTree a g l r).subst σ = cutTree (a.subst σ) (g.subst σ) (l.subst σ) (r.subst σ) := by
  simp only [cutTree,AddressCode.cell,AddressCode.label,AddressCode.quoted,
    AddressCode.pair,AddressCode.pack,AddressCode.app,Term.subst_unary,Term.subst_binary,Term.subst_zero,numberSubst]

theorem clashTreeSub (σ : Fin n → Term m) (a g : Term n) :
    (clashTree a g).subst σ = clashTree (a.subst σ) (g.subst σ) := by
  simp only [clashTree,AddressCode.nil,AddressCode.cell,AddressCode.label,AddressCode.quoted,AddressCode.pair,AddressCode.pack,AddressCode.app,Term.subst_unary,Term.subst_binary,Term.subst_zero,numberSubst]

theorem doubleTreeSub (σ : Fin n → Term m) (a g l : Term n) :
    (doubleTree a g l).subst σ = doubleTree (a.subst σ) (g.subst σ) (l.subst σ) := by
  simp only [doubleTree,AddressCode.one,AddressCode.nil,AddressCode.cell,AddressCode.label,AddressCode.quoted,AddressCode.pair,AddressCode.pack,AddressCode.app,Term.subst_unary,Term.subst_binary,Term.subst_zero,numberSubst]

theorem forkSub (σ : Fin n → Term m) (a b g l r : Term n) :
    (Descend.fork a b g l r).subst σ = Descend.fork (a.subst σ) (b.subst σ) (g.subst σ) (l.subst σ) (r.subst σ) := by
  simp only [Descend.fork,AddressCode.cell,AddressCode.label,AddressCode.quoted,AddressCode.pair,AddressCode.pack,AddressCode.app,Term.subst_unary,Term.subst_binary,Term.subst_zero,numberSubst]

theorem positiveSub (σ : Fin n → Term m) (a g : Term n) :
    (positive a g).subst σ = positive (a.subst σ) (g.subst σ) := by
  simp only [positive,clashTreeSub,deny,cons,Term.subst_binary,numberSubst]

theorem negativeSub (σ : Fin n → Term m) (a g : Term n) :
    (negative a g).subst σ = negative (a.subst σ) (g.subst σ) := by
  simp only [negative,clashTreeSub,doubleTreeSub,deny,cons,Term.subst_binary,numberSubst]

theorem combineSub (σ : Fin n → Term m) (a b g l r : Term n) :
    (combine a b g l r).subst σ = combine (a.subst σ) (b.subst σ) (g.subst σ) (l.subst σ) (r.subst σ) := by
  simp only [combine,forkSub,keepSub,deny,cons,targetJoin,joinCode,tagTerm,Term.subst_binary,numberSubst]

theorem tripleSub (σ : Fin n → Term m) (a b c g v : Term n) :
    (triple a b c g v).subst σ = triple (a.subst σ) (b.subst σ) (c.subst σ) (g.subst σ) (v.subst σ) := by
  simp only [triple,cutSub,combineSub,positiveSub,negativeSub,deny,cons,targetJoin,joinCode,tagTerm,Term.subst_binary,numberSubst]

theorem pairCutSub (σ : Fin n → Term m) (a b g v : Term n) :
    (pairCut a b g v).subst σ = pairCut (a.subst σ) (b.subst σ) (g.subst σ) (v.subst σ) := by
  simp only [pairCut,cutSub,combineSub,positiveSub,negativeSub,deny,cons,targetJoin,joinCode,tagTerm,Term.subst_binary,numberSubst]

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
