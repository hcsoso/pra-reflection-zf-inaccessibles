import TimeTravelZF.BoundaryTITowerRead
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.NumericBridge
open Arithmetic Arithmetic.Program PRLogic PRA Aux
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal TreeScan Library Library.Encode Source.Quote
open TreeScan.Travel.Agreement.ProofTree.Depth
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}
  {xs : List (Term n)} {σ : Nat → Num} {d : Nat} {D : Signed.Atom}
open TreeScan.Travel TreeScan.Travel.Agreement Script.Scan Lowering
open Inputs.Archive.Links.Cert.Vault.Correspondence (agreement)
variable {N p s log f g c u a b : Term n} {A B : Signed.Formula}
open Inputs.Archive Inputs.Archive.Links
open Inputs ProofTree
open Cert (header)
open Track.Batch (baseAt testAt)
variable {z : Term n} {i : Nat}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open Ledger
variable {k : Nat} {tab board bound labels : Term n}
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply (snapshot)
namespace Tower
variable {G : Site n} {T : Signed.Formula}

def target (G : Site n) (u f x c : Term n) :=
  let z := Cert.pointer c
  Formula.conj (Nested.recovered G.level G.budget G.table G.pages G.board G.log G.bound u (tl f) x z)
    (Internal.lower (snd (fst (snd (snd z))))
      (.unary .succ (Funding.required (sourceF (Track.Batch.refAt (fst z))))))

def Checked.callback (t : Checked Δ G u f x c w σ (.neg A)) :
    Proof Δ (.conj (target G u f x c)
      (.conj (compatible (quoted σ A) (tl f)) (agreement w u (quoted σ A) (tl f)))) := by
  have e : Proof Δ (.eq (quoted σ (.neg A)) (tagTerm 8 (quoted σ A))) :=
    Encode.tag 8 (ident _)
  have raw := Links.join t.shape (Links.formulaEq e)
  have eq := tagShape (Inspect.expose raw)
  have link : Proof Δ (agreement u w f (tagTerm 8 (quoted σ A))) :=
    t.link.eqTrans (mapTwo (Partial.Walk.run true) e (.refl _))
  have body := Proof.impElim (Cert.Vault.Dynamic.deniedLink raw link) (headEq _ _)
  exact .conjIntro (.conjIntro (Nested.denial (t.cast eq).tree) (Nested.surplus (t.cast eq).tree))
    (.conjIntro (Signature.reverse (Links.join (Links.peel raw (headEq _ _)) (Links.formulaEq (tailEq _ _))))
      ((mapTwo (Partial.Walk.run true) (tailEq _ _).symmEq (.refl _)).eqTrans body))

def offer (T : Signed.Formula) (G : Site n) (g : Term n) :
    (u f x c w : Term n) → (Nat → Num) → List (Term n) → Nat → Signed.Formula → Formula n
  | _, _, _, _, _, _, _, _, .atom _ => .falsum
  | u, f, x, c, w, σ, xs, i, .neg B =>
    .conj (.conj (target G u f x c)
      (.conj (compatible (quoted σ B) (tl f)) (agreement w u (quoted σ B) (tl f))))
      (packet T g xs (i+2) B)
  | u, f, x, c, w, σ, xs, i, .conj B C =>
    .imp (offer T G g u (lhs f) (lhs x) (lhs c) w σ xs (i+2) B).neg
      (offer T G g u (rhs f) (rhs x) (rhs c) w σ xs (i+2+(Answers.table B).length) C)
  | u, f, x, c, w, σ, xs, i, .ex B =>
    offer T G g (Env.extended true u (lhs x)) (tl f) (rhs x) (lhs c)
      (Env.extended true w (lhs x)) (Aux.under σ) (lhs x :: xs) (i+2) B

end Tower

end TimeTravelZF.Inaccessible.Induction.NumericBridge
