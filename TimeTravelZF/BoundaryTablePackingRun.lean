import TimeTravelZF.BoundaryTablePackingOutput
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

namespace TableCopy

namespace PhysicalBook
open Saved
open Saved.Dependencies (datum context fields terms unpair)
open Travel (size)
variable {book row : Term n} {src₀ dst₀ : Row n}

open Saved.Dependencies.Scope
open Saved.Dependencies.Scope.Coverage (indexOf)
variable {ledger dir vault shelf : Term n}

namespace Resume
open Track.Batch (packet)
variable {T Y Z : Term n}

open Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (callAtWidth computedCall cutGrade)
open Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Queue (cons event driverCode pop emit)
variable {init : Program 1} {advance rest : Program 3}

def runLaw (k : Nat) (init : Program 1) (advance rest : Program 3) (φ : Aux.F) (p i table log ledger book dir vault shelf F pc L R W f x d z w m u l A B c C D q : Term n) :=
  let driver := driverCode init advance rest
  let g := SourceBudget.input k p
  let N := (header g).budget
  let src := here k driver g i
  let ctx := TreeScan.push (Exit.neg f) .zero
  Formula.imp (Inputs.passes (checkCode k (compile k driver)) i g)
    (.imp (queued k init advance rest g i F q)
    (.imp (Placement.part table pc (cutCell F ctx L R))
    (.imp (SourceBudget.funds N src.board (cutCell F ctx L R))
    (.imp (Env.live (width k src.board) (Env.obj W))
    (.imp (state k N src.log table log ledger book dir vault shelf)
    (.imp (.eq B (.unary .succ A))
    (.imp (onPage k N src.log src.board table log f x (Cert.note d) (Cert.pointer d) w m u l A B c C D)
    (.imp (.eq (Exit.neg f) (val (Source.Quote.form φ)))
    (.imp (Cert.matchesAt (Exit.neg f) x d)
    (.imp (Cert.Vault.Frozen.Shadow.valid (Library.Partial.Walk.code W (Exit.neg f)) d z)
    (.imp (Internal.lower src.grade (Denials.rank F))
      (output k init advance rest p i table log ledger book dir vault shelf F pc L W f x d z w m u l A B c C D q))))))))))))

set_option maxHeartbeats 900000 in
def runProof (k : Nat) (init : Program 1) (advance rest : Program 3) (φ : Aux.F) (p i table log ledger book dir vault shelf F pc L R W f x d z w m u l A B c C D q : Term n) :
    Proof Δ (runLaw k init advance rest φ p i table log ledger book dir vault shelf F pc L R W f x d z w m u l A B c C D q) := by
  let driver := driverCode init advance rest
  let g := SourceBudget.input k p
  let N := (header g).budget
  let src := here k driver g i
  let ctx := TreeScan.push (Exit.neg f) .zero
  let Ξ : List (Formula n) := (Internal.lower src.grade (Denials.rank F)) ::
    (Cert.Vault.Frozen.Shadow.valid (Library.Partial.Walk.code W (Exit.neg f)) d z) ::
    (Cert.matchesAt (Exit.neg f) x d) ::
    (.eq (Exit.neg f) (val (Source.Quote.form φ))) ::
    (onPage k N src.log src.board table log f x (Cert.note d) (Cert.pointer d) w m u l A B c C D) ::
    (.eq B (.unary .succ A)) ::
    (state k N src.log table log ledger book dir vault shelf) ::
    (Env.live (width k src.board) (Env.obj W)) ::
    (SourceBudget.funds N src.board (cutCell F ctx L R)) ::
    (Placement.part table pc (cutCell F ctx L R)) ::
    (queued k init advance rest g i F q) ::
    (Inputs.passes (checkCode k (compile k driver)) i g) :: Δ
  repeat apply Proof.impIntro
  have h0 : Proof Ξ (Inputs.passes (checkCode k (compile k driver)) i g) := .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
  have h1 : Proof Ξ (queued k init advance rest g i F q) := .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
  have h2 : Proof Ξ (Placement.part table pc (cutCell F ctx L R)) := .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
  have h3 : Proof Ξ (SourceBudget.funds N src.board (cutCell F ctx L R)) := .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
  have h4 : Proof Ξ (Env.live (width k src.board) (Env.obj W)) := .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  have h5 : Proof Ξ (state k N src.log table log ledger book dir vault shelf) := .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
  have h6 : Proof Ξ (.eq B (.unary .succ A)) := .logical (.premise (.succ (.succ (.succ (.succ (.succ .zero))))))
  have h7 : Proof Ξ (onPage k N src.log src.board table log f x (Cert.note d) (Cert.pointer d) w m u l A B c C D) := .logical (.premise (.succ (.succ (.succ (.succ .zero)))))
  have h8 : Proof Ξ (.eq (Exit.neg f) (val (Source.Quote.form φ))) := .logical (.premise (.succ (.succ (.succ .zero))))
  have h9 : Proof Ξ (Cert.matchesAt (Exit.neg f) x d) := .logical (.premise (.succ (.succ .zero)))
  have h10 : Proof Ξ (Cert.Vault.Frozen.Shadow.valid (Library.Partial.Walk.code W (Exit.neg f)) d z) := .logical (.premise (.succ .zero))
  have h11 : Proof Ξ (Internal.lower src.grade (Denials.rank F)) := .logical (.premise .zero)
  have cmds := commands h1
  have tick := Proof.conjLeft cmds
  have pair := Proof.conjLeft (Proof.conjRight cmds)
  have post := Proof.conjRight (Proof.conjRight cmds)
  have law := roundProof (Δ := Ξ) k driver φ p i table log ledger book dir vault shelf F pc L R W f x d z w m u l A B c C D
  have law := Proof.impElim law h0
  have law := Proof.impElim law tick
  have law := Proof.impElim law pair
  have law := Proof.impElim law h2
  have law := Proof.impElim law h3
  have law := Proof.impElim law h4
  have law := Proof.impElim law h5
  have law := Proof.impElim law h6
  have law := Proof.impElim law h7
  have law := Proof.impElim law h8
  have law := Proof.impElim law h9
  have law := Proof.impElim law h10
  have computed := computedCall pc L log W (TreeScan.push x .zero) ctx
    (TreeScan.push (Cert.note d) .zero) (TreeScan.push (Cert.pointer d) .zero)
    (.conjLeft (Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control.recover h0))
    tick (.conjLeft h3) (.refl _) (Proof.refl (Denials.rank F))
  have cmd := (Proof.conjLeft post).eqTrans computed.symmEq
  have grade := replaceBound (cutGrade tick pair (Ordinary.live (.conjLeft h3))).symmEq (.refl _) h11
  exact .conjIntro (.conjRight post) (.impElim (.impElim law cmd) grade)

set_option maxRecDepth 5000 in
def runInPRA (k : Nat) (init : Program 1) (advance rest : Program 3) (φ : Aux.F) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (runLaw k init advance rest φ
      (.var 27) (.var 26) (.var 25) (.var 24) (.var 23) (.var 22) (.var 21) (.var 20) (.var 19) (.var 18) (.var 17) (.var 16) (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact runProof k init advance rest φ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end Resume
end PhysicalBook
end TableCopy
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
