import TimeTravelZF.BoundarySupplyStaging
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

def test (k : Nat) (driver : Program 3) : Program 2 := .comp (Inputs.Test.code (pattern k driver)) fields

private def left {ys : Fin 2 → Term n} {op : Program 2} (e : Proof Δ (.eq (.app op ys) x)) :
    Proof Δ (.eq (.app (leftCode.apply₁ op) ys) (fst x)) := unaryComp .leftCode _ ys e
private def right {ys : Fin 2 → Term n} {op : Program 2} (e : Proof Δ (.eq (.app op ys) x)) :
    Proof Δ (.eq (.app (rightCode.apply₁ op) ys) (snd x)) := unaryComp .rightCode _ ys e
private def readL {ys : Fin 2 → Term n} {op : Program 2} (e : Proof Δ (.eq (.app op ys) (pair x y))) :
    Proof Δ (.eq (.app (leftCode.apply₁ op) ys) x) := (left e).eqTrans (pairFields.left _ _)
private def readR {ys : Fin 2 → Term n} {op : Program 2} (e : Proof Δ (.eq (.app op ys) (pair x y))) :
    Proof Δ (.eq (.app (rightCode.apply₁ op) ys) y) := (right e).eqTrans (pairFields.right _ _)


set_option maxHeartbeats 1500000 in
def equation (k : Nat) (driver : Program 3) (N p table log j f x t r w m u l A B c C D : Term n) :
    Proof Δ (.eq (.binary (test k driver) (datum j f x t r w m u l A B c C D) (context N p table log))
      (.app (Inputs.Test.code (pattern k driver)) (terms N p table log j f x t r w m u l A B c C D))) := by
  let ys := History.args (datum j f x t r w m u l A B c C D) (context N p table log)
  have input : Proof Δ (.eq (.app (.proj 0) ys) (datum j f x t r w m u l A B c C D)) := .equation (.proj 0 ys)
  have head : Proof Δ (.eq (.app (.proj 1) ys) (context N p table log)) := .equation (.proj 1 ys)
  refine Proof.replaceArgs (f := Inputs.Test.code (pattern k driver)) (xs := argumentTerms ys fields)
    (ys := terms N p table log j f x t r w m u l A B c C D) (.equation (.comp _ fields ys)) ?_
  exact (Annotation.consEq (readL (readL head))
    (Annotation.consEq (readR (readL head))
    (Annotation.consEq (readL (readR head))
    (Annotation.consEq (readR (readR head))
    (Annotation.consEq (readL (readL (readL input)))
    (Annotation.consEq (readL (readR (readL (readL input))))
    (Annotation.consEq (readR (readR (readL (readL input))))
    (Annotation.consEq (readL (readL (readR (readL input))))
    (Annotation.consEq (readR (readL (readR (readL input))))
    (Annotation.consEq (readL (readR (readR (readL input))))
    (Annotation.consEq (readR (readR (readR (readL input))))
    (Annotation.consEq (readL (readL (readR input)))
    (Annotation.consEq (readL (readR (readL (readR input))))
    (Annotation.consEq (readR (readR (readL (readR input))))
    (Annotation.consEq (readL (readL (readR (readR input))))
    (Annotation.consEq (readR (readL (readR (readR input))))
    (Annotation.consEq (readL (readR (readR (readR input))))
    (Annotation.consEq (readR (readR (readR (readR input))))
    (fun i => Fin.elim0 i)))))))))))))))))))

def encode (old : Proof Δ (either k driver N p table log j f x t r w m u l A B c C D)) :
    Proof Δ (Entries.valid (test k driver) (context N p table log) (datum j f x t r w m u l A B c C D)) := by
  rw [← instantiate] at old
  exact (equation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ((Inputs.Test.correct _ (free _ _)).give old)

def decode (old : Proof Δ (Entries.valid (test k driver) (context N p table log) (datum j f x t r w m u l A B c C D))) :
    Proof Δ (either k driver N p table log j f x t r w m u l A B c C D) := by
  rw [← instantiate]
  exact (Inputs.Test.correct _ (free _ _)).take ((equation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symmEq.eqTrans old)


def staged (k : Nat) (driver : Program 3) (g i table log book : Term n) :=
  Entries.allAt (test k driver) book (Dependencies.context g i table log)

def beginRow (old : Proof Δ (Entries.valid (Dependencies.test k)
    (Dependencies.context (header g).budget (here k driver g i).log table log) row)) :
    Proof Δ (Entries.valid (test k driver) (Dependencies.context g i table log) row) := by
  have e := unpair (Δ := Δ) row
  have data := Dependencies.decode ((mapTwo (Dependencies.test k) e (.refl _)).eqTrans old)
  refine (mapTwo (test k driver) e.symmEq (.refl _)).eqTrans (encode (.impIntro ?_))
  exact .absurd (.impElim (.logical (.premise .zero)) (PRA.under _ data))

def convertRows {q₁ q₂ : Program 2} (all : Proof Δ (Entries.allAt q₁ book s))
    (step : ∀ {Γ : List (Formula n)} {x : Term n}, Proof Γ (Entries.valid q₁ s x) →
      Proof Γ (Entries.valid q₂ t x)) :
    Proof Δ (Entries.allAt q₂ book t) :=
  Entries.build (.impIntro (step (Entries.get (PRA.under _ all) (Inputs.available assumeEq))))

def prepare (old : Proof Δ (checked k (header g).budget (here k driver g i).log table log book)) :
    Proof Δ (staged k driver g i table log book) :=
  convertRows old (fun h => beginRow h)

def add (all : Proof Δ (staged k driver g i table log book))
    (clock : Proof Δ (.eq B (.unary .succ A)))
    (live : Proof Δ (armed k driver g i table log f x t r w m u l A B c C D)) :
    Proof Δ (staged k driver g i table log
      (Travel.snoc book (datum (size log) f x t r w m u l A B c C D))) :=
  Entries.append all (encode (.impIntro (PRA.under _ (.conjIntro (.refl _) (.conjIntro clock live)))))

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
