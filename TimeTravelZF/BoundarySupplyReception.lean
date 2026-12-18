import TimeTravelZF.BoundarySupplyFinish
import TimeTravelZF.BoundarySupplyReceive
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


def reception (k : Nat) (term term₀ : Aux.Num) (Γ : Aux.Ctx) (env denial tail : Program 3)
    (readTree gradeAt : Program 1) (p log cs u l A B c C D index r Y : Term n) :=
  let pol := run k term Γ env denial tail readTree gradeAt
  let g := SourceBudget.input k p
  let src := now k pol g .one
  let v := reg k pol g .one
  let pc := Term.ternary (once term Γ) .one v g
  let xs := Term.ternary (Leaf.entries k denial tail) .one v g
  let w := Term.ternary (Leaf.environment k env) .one v g
  let receiver := Term.unary readTree g
  let H := Term.unary gradeAt g
  let N := (header g).budget
  let bank := bankToken pc xs 0
  Formula.imp (Context.checks N (snd (snd g)) (snapshot k src.log src.board) log w
      (TreeScan.ctx pc) xs (TreeScan.push receiver cs))
    (.imp (registered k N src.log src.board receiver u l A B c C D)
      (.imp (Internal.lower (Funding.required (source receiver)) (.unary .succ H))
        (.imp (Internal.lower (now k pol g two).grade H)
          (.imp (Paste.compatibleCall (now k pol g two).board u C receiver w .zero r index Y term term₀)
            (.conj ((reduction k pol (SourceBudget.fuel k)).legalAt p (amount three))
              (Paste.received k pol g .one (pad labels 5) w bank log u receiver r term term₀))))))

def receptionProof (k : Nat) (term term₀ : Aux.Num) (Γ : Aux.Ctx) (env denial tail : Program 3)
    (readTree gradeAt : Program 1) (p log cs u l A B c C D index r Y : Term n) :
    Proof Δ (reception k term term₀ Γ env denial tail readTree gradeAt p log cs u l A B c C D index r Y) := by
  let pol := run k term Γ env denial tail readTree gradeAt
  let g := SourceBudget.input k p
  let src := now k pol g .one
  let v := reg k pol g .one
  let pc := Term.ternary (once term Γ) .one v g
  let xs := Term.ternary (Leaf.entries k denial tail) .one v g
  let w := Term.ternary (Leaf.environment k env) .one v g
  let receiver := Term.unary readTree g
  let N := (header g).budget
  let P := Context.checks N (snd (snd g)) (snapshot k src.log src.board) log w
    (TreeScan.ctx pc) xs (TreeScan.push receiver cs)
  let Q := registered k N src.log src.board receiver u l A B c C D
  let R := Internal.lower (Funding.required (source receiver)) (.unary .succ (.unary gradeAt g))
  let S := Internal.lower (now k pol g two).grade (.unary gradeAt g)
  let T := Paste.compatibleCall (now k pol g two).board u C receiver w .zero r index Y term term₀
  let Θ := T :: S :: R :: Q :: P :: Δ
  have hP : Proof Θ P := .logical (.premise (.succ (.succ (.succ (.succ .zero)))))
  have hQ : Proof Θ Q := .logical (.premise (.succ (.succ (.succ .zero))))
  have hR : Proof Θ R := .logical (.premise (.succ (.succ .zero)))
  have hS : Proof Θ S := .logical (.premise (.succ .zero))
  have hT : Proof Θ T := .logical (.premise .zero)
  have step := play log (ready (Δ := Θ) k term Γ env denial tail readTree gradeAt p)
  have cut := Proof.impElim (Proof.impElim (prove k term Γ env denial tail readTree gradeAt
    p log cs u l A B c C D index) hP) hQ
  have ticket := Proof.conjLeft (Proof.conjLeft cut)
  have run₁ := Proof.impElim (Proof.impElim (Proof.conjRight cut) hR) hS
  have landed := Proof.conjRight (Proof.conjRight run₁)
  have got := Paste.receive (Proof.conjRight (Proof.conjRight step)) ticket
    (Proof.conjLeft landed) (Proof.conjRight landed) hT
  exact .impIntro (.impIntro (.impIntro (.impIntro (.impIntro
    (.conjIntro (.conjLeft (.conjRight run₁)) got)))))

def receptionInPRA (k : Nat) (term term₀ : Aux.Num) (Γ : Aux.Ctx) (env denial tail : Program 3)
    (readTree gradeAt : Program 1) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (reception k term term₀ Γ env denial tail readTree gradeAt
      (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))) :=
  (.allIntro (.allIntro (.allIntro (.allIntro (.allIntro (.allIntro (.allIntro (.allIntro (.allIntro (.allIntro (.allIntro (.allIntro (.allIntro (receptionProof k term term₀ Γ env denial tail readTree gradeAt
    (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))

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
