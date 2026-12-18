import TimeTravelZF.BoundarySupplyHigherWaitStep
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

namespace Physical
open ChoiceBatch (Link linked)
variable {log ctx cs key mark pivot tick₁ tick₂ credit hist₁ hist₂ : Term n}

open Travel.Agreement.ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (noteAt refAt)
variable {receiver : Term n}


namespace Opening
namespace Birth
open Cert.Vault.Special
open Prefix.Check (entries)
variable {ar past : Term n}

namespace OrdinaryCall
variable {table frame deps ann kids : Term n}

open Annotation (keyDot markDot keyData markData counter)
open Travel.Funding (required depth demand)

namespace Saved
open Track.Batch (Directed)
open Prefix.Check (project)
variable {Y Z : Term n}

namespace Dependencies
variable {book row : Term n}
open Travel (size)

variable {T : Term n}
open Track.Batch (packet)

namespace Scope
variable {ledger : Term n}
open Exit (neg)

namespace Coverage
variable {slots : Term n}
open Annotation (consEq)

namespace Directory
variable {dir orig ident : Term n}
open Links.History (item)

namespace Stage

namespace Mobile
variable {pool bound : Term n}

namespace RoofStep

variable {α υ : Nat} {child : Aux.Tree} {bs : List Bool} {env : Term n}
open Command (witnessSite higherBody)

open Positive.FirstCut (continueAt)
variable {cursorCode objectsCode : Program 3}

open Prefix.Check (paged)
open Ledger.Seal

open Regularity
open Ledger.Facts (pt)
variable {α₀ υ₀ : Nat}

open Paste.Route
open ObjectWalk (pairElim)

namespace Higher
open Aux.Boundary (higher localRoofs withHigher)

namespace Control
variable {init : Program 1} {step rest : Program 3}

open Travel.Birth (boundedEdge)

namespace Waiting


theorem free (k : Nat) (N q p u log w ctx xs cs : Term n) :
    QuantifierFree (held k N q p u log w ctx xs cs) :=
  .conj (.eq _ _) (.conj (.eq _ _) (.eq _ _))

def reindex (k : Nat) (policy : Program 3) (g : Term n) (eq : Proof Δ (.eq j i))
    (old : Proof Δ (held k N q (Saved.Pages.pages k policy g i) u log w ctx xs cs)) :
    Proof Δ (held k N q (Saved.Pages.pages k policy g j) u log w ctx xs cs) := by
  have e := mapTwo (Generate.stream k policy) eq (.refl g)
  exact change (mapOne .leftCode (mapOne .leftCode (mapOne .leftCode e))) old

def law (k : Nat) (policy : Program 3) (g i N q u log w ctx xs cs d : Term n) :=
  let j := Term.binary .add i d
  Formula.imp (Inputs.passes (checkCode k policy) j g)
    (.imp (held k N q (Saved.Pages.pages k policy g i) u log w ctx xs cs) (held k N q (Saved.Pages.pages k policy g j) u log w ctx xs cs))

theorem substLaw {m : Nat} (σ : Fin n → Term m) (k : Nat) (policy : Program 3)
    (g i N q u log w ctx xs cs d : Term n) :
    (law k policy g i N q u log w ctx xs cs d).subst σ =
      law k policy (g.subst σ) (i.subst σ) (N.subst σ) (q.subst σ) (u.subst σ) (log.subst σ) (w.subst σ) (ctx.subst σ) (xs.subst σ) (cs.subst σ) (d.subst σ) := by
  simp only [law,Inputs.passes,Inputs.bad,held,Context.checks,Context.base,ProofTree.config,Inputs.aligned,Inputs.bundle,
    snapshot,archive,Prefix.Check.paged,Prefix.Check.body,Prefix.Check.entries,
    Travel.mapped,indices,width,parts,controls,pair,snd,size,Saved.Pages.pages,Generate.decode,Generate.word,fst,
    Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero]

def base (k : Nat) (policy : Program 3) (g i N q u log w ctx xs cs : Term n) :
    Proof Δ (law k policy g i N q u log w ctx xs cs .zero) :=
  .impIntro (.impIntro (reindex _ _ _ (addZero _) (.logical (.premise .zero))))

def advance (ih : Proof Δ (law k policy g i N q u log w ctx xs cs d)) :
    Proof Δ (law k policy g i N q u log w ctx xs cs (.unary .succ d)) := by
  let A := Inputs.passes (checkCode k policy) (.binary .add i (.unary .succ d)) g
  let B := held k N q (Saved.Pages.pages k policy g i) u log w ctx xs cs
  have h : Proof (B :: A :: Δ) A := .logical (.premise (.succ .zero))
  have eq := addSucc (Δ := B :: A :: Δ) i d
  have ok : Proof (B :: A :: Δ) (Inputs.passes (checkCode k policy) (.unary .succ (.binary .add i d)) g) :=
    (mapTwo (Inputs.check _) eq.symmEq (.refl _)).eqTrans h
  have old := Proof.impElim (.impElim (PRA.under B (PRA.under A ih)) (Inputs.previous ok)) (.logical (.premise .zero))
  exact .impIntro (.impIntro (reindex _ _ _ eq (next old ok)))

def inductionLaw (k : Nat) (policy : Program 3) (g i N q u log w ctx xs cs d : Term n) :
    Proof Δ (law k policy g i N q u log w ctx xs cs d) := by
  let A := law k policy (rise g) (rise i) (rise N) (rise q) (rise u) (rise log) (rise w) (rise ctx) (rise xs) (rise cs) (.var 0)
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.imp (free _ _ _ _ _ _ _ _ _ _) (free _ _ _ _ _ _ _ _ _ _))) ?_ ?_
    · simp only [A,Formula.instantiate,substLaw,dropRise,Term.subst,Fin.cases_zero]
      exact base _ _ _ _ _ _ _ _ _ _ _ _
    · simp only [A,atSuccessor,substLaw,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (advance (.logical (.premise .zero)))
  simpa only [A,Formula.instantiate,substLaw,dropRise,Term.subst,Fin.cases_zero] using
    Proof.allElim d h

def keep (ok : Proof Δ (Inputs.passes (checkCode k policy) j g))
    (le : Proof Δ (Internal.lower j i))
    (old : Proof Δ (held k N q (Saved.Pages.pages k policy g i) u log w ctx xs cs)) :
    Proof Δ (held k N q (Saved.Pages.pages k policy g j) u log w ctx xs cs) := by
  have check := (mapTwo (Inputs.check (checkCode k policy)) le (.refl g)).eqTrans ok
  have hit := Proof.impElim (.impElim (inductionLaw k policy g i N q u log w ctx xs cs (.binary .sub j i)) check) old
  exact reindex _ _ _ le.symmEq hit

end Waiting
end Control
end Higher
end RoofStep
end Mobile
end Stage
end Directory
end Coverage
end Scope
end Dependencies
end Saved
end OrdinaryCall
end Birth
end Opening
end Physical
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
