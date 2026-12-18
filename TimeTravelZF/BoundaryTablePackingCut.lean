import TimeTravelZF.BoundaryTablePackingTick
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

namespace Packing
open Travel (snoc)
variable {slots zs : Term n}

open Cert.Vault
variable {φ : Aux.F}

def cutLaw (k : Nat) (driver : Program 3) (φ : Aux.F) (p i table log ledger book dir vault shelf F pc L R W f x d z w m u l A B c C D : Term n) :=
  let g := SourceBudget.input k p
  let N := (header g).budget
  let src := here k driver g i
  let ctx := TreeScan.push (Exit.neg f) .zero
  Formula.imp (Inputs.passes (checkCode k (compile k driver)) i g)
    (.imp (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero)))
    (.imp (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero))
    (.imp (Placement.part table pc (cutCell F ctx L R))
    (.imp (SourceBudget.funds N src.board (cutCell F ctx L R))
    (.imp (Env.live (width k src.board) (Env.obj W))
    (.imp (state k N src.log table log ledger book dir vault shelf)
    (.imp (.eq B (.unary .succ A))
    (.imp (onPage k N src.log src.board table log f x (Cert.note d) (Cert.pointer d) w m u l A B c C D)
    (.imp (.eq (Exit.neg f) (val (Source.Quote.form φ)))
    (.imp (Cert.matchesAt (Exit.neg f) x d)
    (.imp (Frozen.Shadow.valid (Library.Partial.Walk.code W (Exit.neg f)) d z)
      (.conj (Inputs.passes (checkCode k (compile k driver)) (.unary .succ (.unary .succ i)) g)
        (.conj (newCall k driver g i table pc F L log W (TreeScan.push x .zero) ctx
            (TreeScan.push (Cert.note d) .zero) (TreeScan.push (Cert.pointer d) .zero))
          (actual k N (here k driver g (.unary .succ (.unary .succ i))).log table log ledger book dir vault shelf
            F pc L W f x d z w m u l A B c C D (here k driver g (.unary .succ i))))))))))))))))

set_option maxHeartbeats 900000 in
def cutProof (k : Nat) (driver : Program 3) (φ : Aux.F) (p i table log ledger book dir vault shelf F pc L R W f x d z w m u l A B c C D : Term n) :
    Proof Δ (cutLaw k driver φ p i table log ledger book dir vault shelf F pc L R W f x d z w m u l A B c C D) := by
  let g := SourceBudget.input k p
  let N := (header g).budget
  let src := here k driver g i
  let ctx := TreeScan.push (Exit.neg f) .zero
  let Ξ : List (Formula n) := (Frozen.Shadow.valid (Library.Partial.Walk.code W (Exit.neg f)) d z) ::
    (Cert.matchesAt (Exit.neg f) x d) ::
    (.eq (Exit.neg f) (val (Source.Quote.form φ))) ::
    (onPage k N src.log src.board table log f x (Cert.note d) (Cert.pointer d) w m u l A B c C D) ::
    (.eq B (.unary .succ A)) ::
    (state k N src.log table log ledger book dir vault shelf) ::
    (Env.live (width k src.board) (Env.obj W)) ::
    (SourceBudget.funds N src.board (cutCell F ctx L R)) ::
    (Placement.part table pc (cutCell F ctx L R)) ::
    (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero)) ::
    (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero))) ::
    (Inputs.passes (checkCode k (compile k driver)) i g) :: Δ
  repeat apply Proof.impIntro
  have h0 : Proof Ξ (Inputs.passes (checkCode k (compile k driver)) i g) := .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
  have h1 : Proof Ξ (.eq (inputAt k driver g i) (askDraw (Permanent.roof .zero))) := .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))
  have h2 : Proof Ξ (.eq (inputAt k driver g (.unary .succ i)) (askPair .zero)) := .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
  have h3 : Proof Ξ (Placement.part table pc (cutCell F ctx L R)) := .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
  have h4 : Proof Ξ (SourceBudget.funds N src.board (cutCell F ctx L R)) := .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  have h5 : Proof Ξ (Env.live (width k src.board) (Env.obj W)) := .logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))
  have h6 : Proof Ξ (state k N src.log table log ledger book dir vault shelf) := .logical (.premise (.succ (.succ (.succ (.succ (.succ .zero))))))
  have h7 : Proof Ξ (.eq B (.unary .succ A)) := .logical (.premise (.succ (.succ (.succ (.succ .zero)))))
  have h8 : Proof Ξ (onPage k N src.log src.board table log f x (Cert.note d) (Cert.pointer d) w m u l A B c C D) := .logical (.premise (.succ (.succ (.succ .zero))))
  have h9 : Proof Ξ (.eq (Exit.neg f) (val (Source.Quote.form φ))) := .logical (.premise (.succ (.succ .zero)))
  have h10 : Proof Ξ (Cert.matchesAt (Exit.neg f) x d) := .logical (.premise (.succ .zero))
  have h11 : Proof Ξ (Frozen.Shadow.valid (Library.Partial.Walk.code W (Exit.neg f)) d z) := .logical (.premise .zero)
  have now := Proof.conjLeft (Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control.recover h0)
  have prep := ChoiceBatch.prepare now h1 h2 (.refl _) h4
  have first := (Inputs.yes (giveGuard (.conjLeft (.conjLeft prep)))).eqTrans h0
  have reg := Proof.conjLeft (Proof.conjRight prep)
  have step := Proof.conjLeft reg
  have second := (Inputs.yes (giveGuard (.conjLeft step))).eqTrans first
  have parent := OrdinaryCall.arm log (TreeScan.push x .zero) ctx (TreeScan.push (Cert.note d) .zero)
    (TreeScan.push (Cert.pointer d) .zero) now h1 h2 h3 h4 h5
  have pages := Proof.conjLeft (Proof.conjRight (Proof.conjRight (Proof.conjRight step)))
  have old := tickState now h1 (.conjLeft h4) h6
  have child := tickChild now h1 (.conjLeft h4) h8
  exact .conjIntro second (.conjIntro parent
    (registerChild (src := here k driver g (.unary .succ i)) F pc L pages
      (.conjLeft (.conjRight reg)) old h7 child h9 h10 h11))

set_option maxRecDepth 5000 in
def cutInPRA (k : Nat) (driver : Program 3) (φ : Aux.F) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (cutLaw k driver φ
      (.var 26) (.var 25) (.var 24) (.var 23) (.var 22) (.var 21) (.var 20) (.var 19) (.var 18) (.var 17) (.var 16) (.var 15) (.var 14) (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0))))))))))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact cutProof k driver φ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

end Packing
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
