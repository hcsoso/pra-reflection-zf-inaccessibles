import TimeTravelZF.CertificateOpenErase

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.OpenCode
open Program Stopping Coding PRLogic Scan
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction.Transfer
open Matrix (rows objects numbers)
open Rows (represents)
variable {n m k : Nat} {Γ : Ctx} {B : F}

open ArithTransfer Rows
open Matrix (payload bad)
open Aux.Union (tail)

def part (A : Signed.Formula) (k : Nat) :=
  (object k A).conj (numeric Signed.Term.var A).neg
def inside (A : Signed.Formula) (k : Nat) (J : Ctx) :=
  object k A :: (numeric Signed.Term.var A).neg :: leastInductive k :: part A k :: J

def payloadDer (A : Signed.Formula) (ok : A.arity ≤ k) {J : Ctx}
    (body : payload A k ∈ J) (args : ∀ j < k, represents (.var j) j ∈ J) : Der (k+1) k J := by
  refine Der.unpack body (Der.unpack (List.mem_cons_of_mem _ (List.mem_cons_self ..)) ?_)
  have data : Inputs (k+1) k k 0 Signed.Term.var J :=
    ⟨by omega,fun _ t => t,args⟩
  exact (formulas A).read (((data.cons _).cons _).cons _ |>.cons _) ok (Nat.lt_succ_self _)
    (tail (List.mem_cons_self ..)) (List.mem_cons_self ..)
    (List.mem_cons_of_mem _ (List.mem_cons_self ..))

def rowDer (A : Signed.Formula) (ok : A.arity ≤ k) (h : rows k (payload A k) ∈ Γ) :
    Der (k+1) k Γ :=
  Matrix.unpackRows k h (fun b args _ => payloadDer A ok b args)

def objectDer (A : Signed.Formula) (ok : A.arity ≤ k) (h : Specialize.base A k ∈ Γ) :
    Der 0 (0+k) Γ := by
  refine Matrix.openObjects (k+1) (B := Specialize.body A k) h ?_
  intro G g
  rw [Nat.zero_add,Nat.zero_add]
  exact rowDer A ok g

theorem eraseRow (A : Signed.Formula) (ok : A.arity ≤ k) (h : Specialize.body A k ∈ Γ) :
    (show Der (0+(k+1)) (0+k) Γ from by
      rw [Nat.zero_add,Nat.zero_add]
      exact rowDer A ok h).erase = (rowDer A ok h).erase := by
  let p := rowDer A ok h
  exact (eraseCast (Nat.zero_add (k+1)).symm
    (cast (congrArg (fun i => Der (k+1) i Γ) (Nat.zero_add k).symm) p)).trans
    (eraseCastN (Nat.zero_add k).symm p)

def levelN (A : Signed.Formula) (k : Nat) :=
  Part.number.finish (Specialize.base A k) k [bad A k]
def levelO (A : Signed.Formula) (k : Nat) :=
  Part.object.finish (Specialize.body A k) (k+1) (levelN A k)
def levelR (A : Signed.Formula) (k : Nat) :=
  Part.row.finish (payload A k) k (levelO A k)
def level (A : Signed.Formula) (k : Nat) := inside A k (levelR A k)

def cover (A : Signed.Formula) (k : Nat) (t : Tree) :=
  Part.number.build (Specialize.base A k) k
    (Part.object.build (Specialize.body A k) (k+1)
      (Part.row.build (payload A k) k
        (.unpack (leastInductive k) (part A k) (.unpack (object k A) (numeric Signed.Term.var A).neg t))))

theorem erase (A : Signed.Formula) (ok : A.arity ≤ k) :
    ∃ (data : Inputs (k+1) k k 0 Signed.Term.var (level A k))
      (hl : leastInductive k ∈ level A k) (ho : object k A ∈ level A k)
      (hn : (numeric Signed.Term.var A).neg ∈ level A k),
    (Matrix.derive A ok).erase =
      cover A k ((formulas A).read data ok (Nat.lt_succ_self _) hl ho hn).erase := by
  obtain ⟨h,e⟩ := openNumbers (n := 0) (m := 0) (k := k) (Γ := [bad A k])
    (B := Specialize.base A k) (List.mem_cons_self ..) (fun a => objectDer A ok a)
  obtain ⟨g,f⟩ := openObjects (n := 0) (m := 0+k) (k := k+1) (Γ := levelN A k)
    (B := Specialize.body A k) h (fun {G} a => by
      rw [Nat.zero_add,Nat.zero_add]
      exact rowDer A ok a)
  rw [eraseRow] at f
  change (objectDer A ok h).erase = _ at f
  rw [f] at e
  obtain ⟨b,args,_,l⟩ := unpackRows (n := k+1) (m := k) (k := k) (Γ := levelO A k)
    (B := payload A k) g (fun b args _ => payloadDer A ok b args)
  change (rowDer A ok g).erase = _ at l
  rw [l] at e
  have data : Inputs (k+1) k k 0 Signed.Term.var (levelR A k) :=
    ⟨by omega,fun _ t => t,args⟩
  refine ⟨(((data.cons _).cons _).cons _ |>.cons _), ?_, ?_, ?_, e⟩
  · exact tail (List.mem_cons_self ..)
  · exact List.mem_cons_self ..
  · exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

end TimeTravelZF.Arithmetic.Certificate.OpenCode