import TimeTravelZF.CertificateSessionMinimumSeedProposalBookTermsSubLogic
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

open AddressCode (liftO)

theorem witnessSub (σ : Fin n → Term m) (a g l : Term n) :
    (AddressCode.witness a g l).subst σ = AddressCode.witness (a.subst σ) (g.subst σ) (l.subst σ) := by
  simp only [AddressCode.witness,AddressCode.one,AddressCode.nil,AddressCode.cell,AddressCode.label,AddressCode.quoted,AddressCode.pair,AddressCode.pack,AddressCode.app,Term.subst_unary,Term.subst_binary,Term.subst_zero,numberSubst]

theorem unpackSub (σ : Fin n → Term m) (a b g l : Term n) :
    (AddressCode.unpack a b g l).subst σ = AddressCode.unpack (a.subst σ) (b.subst σ) (g.subst σ) (l.subst σ) := by
  simp only [AddressCode.unpack,AddressCode.one,AddressCode.nil,AddressCode.cell,AddressCode.label,AddressCode.quoted,AddressCode.pair,AddressCode.pack,AddressCode.app,Term.subst_unary,Term.subst_binary,Term.subst_zero,numberSubst]

theorem liftOSub (σ : Fin n → Term m) (g : Term n) :
    (liftO g).subst σ = liftO (g.subst σ) := by
  simp only [liftO,Term.subst_binary,Term.subst_zero]

theorem singleTreeSub (σ : Fin n → Term m) (a g l : Term n) :
    (Shell.singleTree a g l).subst σ = Shell.singleTree (a.subst σ) (g.subst σ) (l.subst σ) := by
  simp only [Shell.singleTree,Shell.ex,witnessSub,keepSub,liftOSub,cons,tagTerm,Term.subst_binary,numberSubst]

theorem zeroTreeSub (σ : Fin n → Term m) (a b g l : Term n) :
    (Shell.zeroTree a b g l).subst σ = Shell.zeroTree (a.subst σ) (b.subst σ) (g.subst σ) (l.subst σ) := by
  simp only [Shell.zeroTree,Opening.Specialize.openAt,Elevate.run,liftO,cons,Term.subst_one,Term.subst_ternary,AddressCode.one,AddressCode.nil,AddressCode.cell,AddressCode.label,AddressCode.quoted,AddressCode.pair,AddressCode.pack,AddressCode.app,Term.subst_unary,Term.subst_binary,Term.subst_zero,numberSubst]

theorem supplyTreeSub (σ : Fin n → Term m) (t g : Term n) :
    (Shell.supplyTree t g).subst σ = Shell.supplyTree (t.subst σ) (g.subst σ) := by
  simp only [Shell.supplyTree,recipeSub,List.map_cons,List.map_nil,argSubst]

theorem chooseTreeSub (σ : Fin n → Term m) (t b g l : Term n) :
    (Shell.chooseTree t b g l).subst σ = Shell.chooseTree (t.subst σ) (b.subst σ) (g.subst σ) (l.subst σ) := by
  simp only [Shell.chooseTree,Shell.ex,cutSub,repSub,singleTreeSub,zeroTreeSub,supplyTreeSub,tagTerm,Term.subst_binary,Term.subst_zero,numberSubst]

theorem readTreeSub (σ : Fin n → Term m) (t j a g v : Term n) :
    (readTree t j a g v).subst σ = readTree (t.subst σ) (j.subst σ) (a.subst σ) (g.subst σ) (v.subst σ) := by
  simp only [readTree,singleTreeSub,cons,deny,repSub,Term.subst_binary,numberSubst]

theorem giveTreeSub (σ : Fin n → Term m) (x t j a g v : Term n) :
    (giveTree x t j a g v).subst σ = giveTree (x.subst σ) (t.subst σ) (j.subst σ) (a.subst σ) (g.subst σ) (v.subst σ) := by
  simp only [giveTree,chooseTreeSub,keepSub,seqSub,repSub,liftOSub,cons,deny,tagTerm,Term.subst_binary,Term.subst_unary,Term.subst_zero,numberSubst]

theorem linkReadSub (σ : Fin n → Term m) (a b c x y g l r u : Term n) :
    (Shell.linkRead a b c x y g l r u).subst σ = Shell.linkRead (a.subst σ) (b.subst σ) (c.subst σ) (x.subst σ) (y.subst σ) (g.subst σ) (l.subst σ) (r.subst σ) (u.subst σ) := by
  simp only [Shell.linkRead,Shell.inner,unpackSub,keepSub,cutSub,deny,cons,targetJoin,joinCode,tagTerm,Term.subst_binary,numberSubst]

theorem linkGiveSub (σ : Fin n → Term m) (a b c x y g l r u : Term n) :
    (Shell.linkGive a b c x y g l r u).subst σ = Shell.linkGive (a.subst σ) (b.subst σ) (c.subst σ) (x.subst σ) (y.subst σ) (g.subst σ) (l.subst σ) (r.subst σ) (u.subst σ) := by
  simp only [Shell.linkGive,Shell.inner,forkSub,keepSub,deny,cons,targetJoin,joinCode,tagTerm,Term.subst_binary,numberSubst]

theorem succReadTreeSub (σ : Fin n → Term m) (x j a g v : Term n) :
    (succReadTree x j a g v).subst σ = succReadTree (x.subst σ) (j.subst σ) (a.subst σ) (g.subst σ) (v.subst σ) := by
  simp only [succReadTree,readTreeSub,unpackSub,cutSub,seqSub,keepSub,succApplySub,succAtSub,nextTerm,repSub,liftOSub,deny,cons,targetJoin,joinCode,tagTerm,Term.subst_binary,numberSubst,Term.subst_unary,Term.subst_zero]

theorem succGiveTreeSub (σ : Fin n → Term m) (x j a g v : Term n) :
    (succGiveTree x j a g v).subst σ = succGiveTree (x.subst σ) (j.subst σ) (a.subst σ) (g.subst σ) (v.subst σ) := by
  simp only [succGiveTree,giveTreeSub,forkSub,seqSub,keepSub,succApplySub,succAtSub,nextTerm,repSub,liftOSub,deny,cons,targetJoin,joinCode,tagTerm,Term.subst_binary,numberSubst,Term.subst_unary,Term.subst_zero]

theorem binaryReadTreeSub (σ : Fin n → Term m) (k : Nat) (x y j a b g l r : Term n) :
    (binaryReadTree k x y j a b g l r).subst σ = binaryReadTree k (x.subst σ) (y.subst σ) (j.subst σ) (a.subst σ) (b.subst σ) (g.subst σ) (l.subst σ) (r.subst σ) := by
  simp only [binaryReadTree,readTreeSub,linkReadSub,seqSub,keepSub,binaryApplySub,binaryAtSub,binaryTerm,repSub,twiceUp,two,liftOSub,Shell.inner,deny,cons,targetJoin,joinCode,tagTerm,Term.subst_binary,numberSubst,Term.subst_unary,Term.subst_zero,Term.subst_one]

theorem binaryGiveTreeSub (σ : Fin n → Term m) (k : Nat) (x y j a b g l r : Term n) :
    (binaryGiveTree k x y j a b g l r).subst σ = binaryGiveTree k (x.subst σ) (y.subst σ) (j.subst σ) (a.subst σ) (b.subst σ) (g.subst σ) (l.subst σ) (r.subst σ) := by
  simp only [binaryGiveTree,giveTreeSub,linkGiveSub,seqSub,keepSub,binaryApplySub,binaryAtSub,binaryTerm,repSub,twiceUp,two,liftOSub,Shell.inner,deny,cons,targetJoin,joinCode,tagTerm,Term.subst_binary,numberSubst,Term.subst_unary,Term.subst_zero,Term.subst_one]

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Terms
