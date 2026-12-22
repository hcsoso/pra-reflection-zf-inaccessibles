import TimeTravelZF.CertificateSessionMinimumSeedProposalBookAtomCode
import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedDescentBinder
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan
open TreeScan.Travel.Agreement hiding project
open Uniform.Fields.SeedScanner
open ClaimCode.Path.ArithmeticRead (direct directValid)
open ClaimCode.Path (fromEnv)
open Template (Row HistoryRow)
open Template.Standard (Admissible)
open Pattern (Slots)
open MinimumFold.Pack (Expressible)
open MinimumFold.Pack.ContextCode
open Uniform (hypotheses)
variable {n m d : Nat} {Δ : List (Formula n)} {Γ : List (Formula 2)}
variable {w g a b c x y z : Term 2} {L : HistoryInduction.Language}
set_option maxHeartbeats 450000
set_option maxRecDepth 7500
set_option pp.maxSteps 130
open TreeScan.Travel (size cat catNil)
open CompileTerm.Checked.Cursor (post state subState preNil atTail atHead splitPost atEnd)
variable {i t : Term n}
open TreeScan.Travel.Inputs.Test (termEq)
open Inaccessible.Deduction.Permanent.Merge.Reserve.History (numberSubst)
variable {e p q r u v : Term n}
open TreeScan.Travel (fst snd pair)
open MinimumFold.Pack (bind)
open PathFold.Packed
open Loop (X I)
open TreeScan.Travel.Inputs
open TreeScan.Travel (Law catCons)
open Scan.MP
open Stopping
open Uniform.Fields.SeedScanner.Quote (Link)
open SourceProgram.Checked.AllowanceRead (target)
open Safe (apply3)


namespace Descent
open TupleCode (first rest)
open Script.Scan (nonzeroTerm liveEq)
open Traversal (Rules choose)
attribute [local irreducible] Arithmetic.Certificate.program
variable {x y z a b d k s l h j w : Term n}



open Descend (widthAt flag localCtx pos opp deny)
open TreeScan (present)
variable {P : Program 2} {atom binder : Term 3}

open Script.Scan (needLive passLive)
open ArityProgram (formulaArity)
open Descend (arg nextNeg nextConj nextEx)


open OpenCode (Part)
open TreeScan (memTransport presentHead presentTail)
open NumberLift (canonical pairCtx renameCtx)
variable {g : Term n}

open Lowering
open Opening (C R good)
open TreeScan (clashCell cutCell unaryCell terminal deniedCtx)
open TreeSyntax (ok)
open Evaluation (raw)
variable {S : Opening.Supports .number P NumberLift.check}

open Inaccessible.Induction Aux Aux.Replay
open TreeScan.Library.Encode (val ident)
open Source.Quote (form num lit)


namespace Shell
open Shape.Compare.Local (has)
open Shape.Compare
variable {c : Term n}


open TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related.Instantiation (concrete)
open Opening.Specialize (Support)
open NumberLift (fixed term)
open Terms (rep repFixed)
open Shape.Compare (number relation)
open Local (tail head pick)
variable (S : Opening.Supports .number P NumberLift.check) (T : Support P concrete) (B : Books P)


open AddressCode (liftO)


open Terms (Machine Cases graph)
open BodyInduction (twice)
variable {M : Machine} (D : Cases P M)


open Translation (split)
open Elevate (joinMap tagMap)
open BodyInduction (atomP appTag appPair)
open TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer.Descent.Bind (witnessSub unpackSub openAtSub)
open Terms (recipeSub argSubst forkSub cutSub keepSub clashTreeSub doubleTreeSub)
open Shape.Compare.Local (resolve rejectPair useIff applyArrow refute)
set_option maxHeartbeats 950000
theorem closeSub (σ : Fin n → Term m) (r : Bool) (q : Aux.Rows.Test) (x y g : Term n) :
    (closeTree r q x y g).subst σ = closeTree r q (x.subst σ) (y.subst σ) (g.subst σ) := by
  cases r <;> simp only [closeTree,Local.resolve,seats,side,Local.pick,applyArrow,useIff,rejectPair,Local.refute,
    Shape.Compare.bad,Shape.Compare.equiv,Shape.Compare.arrow,Shape.Compare.relation,Shape.Compare.number,Shape.Compare.tree,Shape.Compare.args,recipeSub,
    List.map_cons,List.map_nil,argSubst,forkSub,cutSub,clashTreeSub,doubleTreeSub,unpackSub,
    Terms.rep,TreeScan.rendered,deny,cons,targetJoin,joinCode,tagTerm,pair,
    Term.subst_binary,Term.subst_unary,numberSubst,Term.subst_one,Term.subst_zero,
    Bool.false_eq_true,ite_false,ite_true]

theorem chooseSub (σ : Fin n → Term m) (t b g l : Term n) :
    (chooseTree t b g l).subst σ = chooseTree (t.subst σ) (b.subst σ) (g.subst σ) (l.subst σ) := by
  simp only [chooseTree,singleTree,zeroTree,supplyTree,cutSub,witnessSub,keepSub,openAtSub,
    liftO,Elevate.run,recipeSub,List.map_cons,List.map_nil,argSubst,ex,Terms.rep,cons,
    targetJoin,joinCode,tagTerm,pair,Term.subst_binary,Term.subst_unary,Term.subst_ternary,
    numberSubst,Term.subst_one,Term.subst_zero]

theorem treeSub (σ : Fin n → Term m) (r : Bool) (q : Aux.Rows.Test) (k x y g : Term n) :
    (atomTree M r q k x y g).subst σ =
      atomTree M r q (k.subst σ) (x.subst σ) (y.subst σ) (g.subst σ) := by
  cases r <;> simp only [atomTree,twoRead,twoGive,placed,inputs,temp,matrix,chooseSub,
    linkRead,linkGive,inner,singleTree,keepSub,cutSub,forkSub,witnessSub,unpackSub,closeSub,
    runAt,Terms.run,Terms.seed,Terms.frame,Terms.rep,graphAt,Terms.graph,Terms.source,
    Traversal.choose,BodyInduction.entry,BodyInduction.twice,relation,ex,liftO,twiceCtx,
    TreeScan.rendered,deny,cons,targetJoin,joinCode,tagTerm,pair,fst,snd,
    Term.subst_ternary,Term.subst_binary,Term.subst_unary,numberSubst,Term.subst_one,
    Term.subst_zero,Bool.false_eq_true,ite_false,ite_true]

end Shell
end Descent
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
