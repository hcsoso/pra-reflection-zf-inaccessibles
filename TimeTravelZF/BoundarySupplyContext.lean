import TimeTravelZF.BoundarySupplyDebit

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Launch
variable {driver : Program 3}

namespace BankSeed
variable {X W I U V : Term n}

namespace Numerals
variable {M : Term n}

namespace Batch
variable {P Q : Term n}

namespace Supply
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open Source.Quote (num)
variable {pc xs : Term n} {idx depth nums : Nat} {term : Aux.Num} {Γ : Aux.Ctx}
variable {PC EnvCode Values fallback : Program 3}

namespace Preserve
open Travel.Agreement.ProofTree
open Prefix.Check (entries body project)
open Track.Batch (Directed)
variable {log ctx cs : Term n}

def transport (pages : Proof Δ (.eq P p)) (eq : Proof Δ (.eq B b))
    (old : Proof Δ (Context.checks N q (snapshot k p b) log w ctx xs cs)) :
    Proof Δ (Context.checks N q (snapshot k P B) log w ctx xs cs) := by
  have ds := mapTwo (Lists.transform (Prefix.Check.reader k))
    (mapOne Lists.indices (mapOne (Machine.width k) eq)) eq
  have ar := mapTwo (Lists.transform (pageReader k)) pages (.refl .zero)
  have graph := mapOne .leftCode (mapOne .rightCode eq)
  have st : Proof Δ (.eq (snapshot k P B) (snapshot k p b)) :=
    mapTwo .pairCode ar (mapTwo .pairCode ds (mapTwo .pairCode graph (mapOne .rightCode (mapOne .rightCode (mapOne .rightCode eq)))))
  have base := mapTwo .pairCode (mapTwo .pairCode (.refl N) (mapTwo .pairCode (.refl q)
    (mapTwo .pairCode st (.refl log)))) (.refl w)
  exact .conjIntro (.conjLeft old) (.conjIntro (.conjLeft (.conjRight old))
    ((mapTwo (Inputs.check (Inputs.inspect Context.test)) (.refl _)
      (mapTwo .pairCode base (.refl _))).eqTrans (.conjRight (.conjRight old))))

def law (k : Nat) (N q M p b x log w ctx xs cs i : Term n) :=
  Formula.imp (inBoard k b x)
    (.imp (Context.checks N q (snapshot k p b) log w ctx xs cs)
      (Context.checks N q (snapshot k (pagesAt k M p b x i) (boardAt k M p b x i)) log w ctx xs cs))

theorem substLaw {m : Nat} (σ : Fin n → Term m) (k : Nat)
    (N q M p b x log w ctx xs cs i : Term n) :
    (law k N q M p b x log w ctx xs cs i).subst σ =
      law k (N.subst σ) (q.subst σ) (M.subst σ) (p.subst σ) (b.subst σ) (x.subst σ)
        (log.subst σ) (w.subst σ) (ctx.subst σ) (xs.subst σ) (cs.subst σ) (i.subst σ) := by
  simp only [law,Context.checks,Context.base,ProofTree.config,Inputs.aligned,Inputs.bundle,
    Inputs.passes,Inputs.bad,size,snapshot,Prefix.Check.paged,archive,Prefix.Check.body,
    Prefix.Check.entries,mapped,indices,parts,controls,inBoard,Internal.lower,pagesAt,boardAt,output,
    Permanent.run,runBatch,Target.pair,batchCode,width,pair,tl,fst,snd,Formula.subst,
    Term.subst_binary,Term.subst_ternary,Term.subst_unary,Term.subst_zero]

def insert (M c x : Term n) (old : Proof Δ (Context.checks N q (snapshot k p b) log w ctx xs cs)) :
    Proof Δ (Context.checks N q (snapshot k (savedPage p b) (put k M p b c x)) log w ctx xs cs) :=
  birth M c (level k b x) .zero (.binary (Machine.insertEdges k) b x) old

def initial (k : Nat) (N q M p b x log w ctx xs cs : Term n) :
    Proof Δ (law k N q M p b x log w ctx xs cs .zero) := by
  let A := inBoard k b x
  let B := Context.checks N q (snapshot k p b) log w ctx xs cs
  have hx : Proof (B :: A :: Δ) A := .logical (.premise (.succ .zero))
  have old : Proof (B :: A :: Δ) B := .logical (.premise .zero)
  have eq := readBack (firstOutput M p hx)
  exact .impIntro (.impIntro (transport (leftField eq) (rightField eq) (insert M .zero x old)))

def step (ih : Proof Δ (law k N q M p b x log w ctx xs cs i)) :
    Proof Δ (law k N q M p b x log w ctx xs cs (.unary .succ i)) := by
  let A := inBoard k b x
  let B := Context.checks N q (snapshot k p b) log w ctx xs cs
  have hx : Proof (B :: A :: Δ) A := .logical (.premise (.succ .zero))
  have old := Proof.impElim (.impElim (PRA.under B (PRA.under A ih)) hx)
    (.logical (.premise .zero))
  have eq := readBack (nextOutput (success M p i hx))
  exact .impIntro (.impIntro (transport (leftField eq) (rightField eq)
    (insert M .one (point k b i) old)))

def all (k : Nat) (N q M p b x log w ctx xs cs i : Term n) :
    Proof Δ (law k N q M p b x log w ctx xs cs i) := by
  let A := law k (rise N) (rise q) (rise M) (rise p) (rise b) (rise x)
    (rise log) (rise w) (rise ctx) (rise xs) (rise cs) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.imp
      (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _)))
      (.conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))))) ?_ ?_
    · simp only [A,Formula.instantiate,substLaw,dropRise,Term.subst,Fin.cases_zero]
      exact initial _ _ _ _ _ _ _ _ _ _ _ _
    · simp only [A,atSuccessor,substLaw,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (step (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,substLaw,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim i h

def draw (M i : Term n) (hx : Proof Δ (inBoard k b x))
    (old : Proof Δ (Context.checks N q (snapshot k p b) log w ctx xs cs)) :
    Proof Δ (Context.checks N q
      (snapshot k (pagesAt k M p (debit b) x i) (boardAt k M p (debit b) x i)) log w ctx xs cs) :=
  .impElim (.impElim (all _ _ _ _ _ _ _ _ _ _ _ _ _) (chargedLive hx)) (pay old)

end Preserve
end Supply
end Batch
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
