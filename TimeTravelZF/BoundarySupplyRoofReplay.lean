import TimeTravelZF.BoundarySupplyRoofComplete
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

def requestAt (eq : Proof Δ (.eq env (Env.obj w)))
    (cmd : Proof Δ (.eq (inputAt k driver g i) (askDraw (Permanent.roof (Env.get env (.numeral υ)))))) :
    Proof Δ (.eq (inputAt k driver g i) (askDraw (Permanent.roof (pt w (.numeral υ))))) :=
  cmd.eqTrans (mapTwo .pairCode (.refl _) (mapTwo .pairCode (.refl _)
    (mapTwo .nodeCode (.refl _) (mapTwo getDefault eq (.refl _)))))

def replayStep {F₀ : Formula n} (L : Term n)
    (start : Proof Δ (Stage.ready k driver ledger dir g i table log book ctx deps ann kids slots))
    (id₀ : Proof Δ (identityAt k driver g i))
    (rows : Proof Δ (rowsAt k driver g i q log w ctx xs cs))
    (site : Proof Δ (Travel.slot ctx r (tagTerm 8 (formulaAt α υ))))
    (saved : Proof Δ (Travel.slot cs r receiver))
    (reg : Proof Δ (registration k driver g i (Physical.note receiver) u l A B c C D))
    (cmd : Proof Δ (.eq (inputAt k driver g (.unary .succ i))
      (OrdinaryCall.request (Physical.note receiver) (Physical.source receiver))))
    (le : Proof Δ (Internal.lower (here k driver g (.unary .succ i)).grade
      (Denials.rank (Physical.source receiver))))
    (shape : Proof Δ (.eq (Physical.source receiver) (formulaAt α₀ υ₀)))
    (entered₀ : Proof Δ F₀)
    (done : Proof Δ (supplied k driver ledger dir g i table log book ctx deps ann kids slots bound pool (pt w (.numeral α)) (pt w (.numeral υ)))) :
    Proof Δ (.conj (supplied k driver ledger dir g i table log book ctx deps ann kids slots bound pool (pt w (.numeral α)) (pt w (.numeral υ)))
      (.conj F₀ (.conj (inFrame k α₀ υ₀ driver g i receiver u)
        (roundTrip k α υ α₀ υ₀ driver g i q log L w ctx xs cs receiver u l A B c C D)))) :=
  .conjIntro done (.conjIntro entered₀
    (verify L (.conjLeft start) id₀ rows site saved reg cmd le shape (.conjLeft done)))

def replayLaw (k α υ α₀ υ₀ depth nums : Nat) (child : Aux.Tree) (Γ : Aux.Ctx)
    (cursorCode objectsCode fallback : Program 3) (ledger dir g i table log book ctx deps ann kids slots bound pool q w L xs cs r receiver u l A B c C D : Term n) :=
  let driver := dispatch k cursorCode objectsCode fallback
  let pc := readAt k driver cursorCode g i
  let env := readAt k driver objectsCode g i
  let b := (here (k+1) driver g (clockAt i)).board
  let z := Env.get (Env.obj w) (.numeral α)
  let j := Env.get (Env.obj w) (.numeral υ)
  Formula.imp (Stage.ready (k+1) driver ledger dir g (clockAt i) table log book ctx deps ann kids slots)
    (.imp (live (k+1) driver g (clockAt i) table log bound pool)
    (.imp (.eq pc (code (witnessSite α υ depth nums child Γ)))
    (.imp (Internal.lower (size env) (.numeral depth))
    (.imp (nonzeroTerm (Frame.fuel b))
    (.imp (Frame.inside (k+1) b z j)
    (.imp (.eq env (Env.obj w))
    (.imp (identityAt (k+1) driver g (clockAt i))
    (.imp (rowsAt (k+1) driver g (clockAt i) q log w ctx xs cs)
    (.imp (Travel.slot ctx r (tagTerm 8 (formulaAt α υ)))
    (.imp (Travel.slot cs r receiver)
    (.imp (registration (k+1) driver g (clockAt i) (Physical.note receiver) u l A B c C D)
    (.imp (.eq (inputAt (k+1) driver g (.unary .succ (clockAt i)))
      (OrdinaryCall.request (Physical.note receiver) (Physical.source receiver)))
    (.imp (Internal.lower (here (k+1) driver g (.unary .succ (clockAt i))).grade
      (Denials.rank (Physical.source receiver)))
    (.imp (.eq (Physical.source receiver) (formulaAt α₀ υ₀))
    (.conj (supplied (k+1) driver ledger dir g (clockAt i) table log book ctx deps ann kids slots bound pool z j)
      (.conj (entered k α υ depth Γ pc env (width (k+1) b))
        (.conj (inFrame (k+1) α₀ υ₀ driver g (clockAt i) receiver u)
          (roundTrip (k+1) α υ α₀ υ₀ driver g (clockAt i) q log L w ctx xs cs receiver u l A B c C D))))))))))))))))))

def replayLawProof (α₀ υ₀ : Nat) (cursorCode objectsCode fallback : Program 3)
    (path : Reach (Theory.Compile.TowerReplay.start k) bs (witnessSite α υ depth nums child Γ))
    (ledger dir g i table log book ctx deps ann kids slots bound pool q w L xs cs r receiver u l A B c C D : Term n) :
    Proof Δ (replayLaw k α υ α₀ υ₀ depth nums child Γ cursorCode objectsCode fallback ledger dir g i table log book ctx deps ann kids slots bound pool q w L xs cs r receiver u l A B c C D) := by
  unfold replayLaw
  dsimp only
  repeat apply Proof.impIntro
  exact replayStep L (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
    (.logical (.premise (.succ (.succ (.succ (.succ (.succ .zero)))))))
    (.logical (.premise (.succ (.succ (.succ (.succ .zero))))))
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero))))
    (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero))
    (enter _ path (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))) (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))
    (supply (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))
      (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))
      (requestAt (env := readAt k (dispatch k cursorCode objectsCode fallback) objectsCode g i)
        (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
        (request (cursorCode := cursorCode) (objectsCode := objectsCode) (fallback := fallback)
          (i := i) (g := g) path (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))
      (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))
      (.logical (.premise (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))

def replayInPRA (α₀ υ₀ : Nat) (cursorCode objectsCode fallback : Program 3)
    (path : Reach (Theory.Compile.TowerReplay.start k) bs (witnessSite α υ depth nums child Γ)) : Proof (n := 0) []
    (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (.all (replayLaw k α υ α₀ υ₀ depth nums child Γ cursorCode objectsCode fallback
      (.var 27) (.var 26) (.var 25) (.var 24) (.var 23) (.var 22) (.var 21) (.var 20) (.var 19) (.var 18) (.var 17) (.var 16) (.var 15) (.var 14)
      (.var 13) (.var 12) (.var 11) (.var 10) (.var 9) (.var 8) (.var 7) (.var 6) (.var 5) (.var 4) (.var 3) (.var 2) (.var 1) (.var 0)))))))))))))))))))))))))))))) := by
  repeat apply Proof.allIntro
  exact replayLawProof α₀ υ₀ cursorCode objectsCode fallback path _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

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
