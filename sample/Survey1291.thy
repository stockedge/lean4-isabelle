theory Survey1291 imports Main "HOL.Rat" begin
unbundle bit_operations_syntax
lemma residue_mono: "m dvd n \<Longrightarrow> x mod m \<le> x mod n" for m n x :: nat
  by (metis mod_mod_cancel mod_less_eq_dividend)
method_setup bridge_ideal = \<open>
  Scan.succeed (fn ctxt =>
    let
      fun prove {context = c, prems, concl, ...} =
        let
          val (lhs,rhs) = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.term_of concl))
          val T = fastype_of lhs
        in
          if T = HOLogic.unitT then no_tac
          else let
          fun bin n = Const (n,T --> T --> T)
          fun diff (x,y) = bin @{const_name minus} $ x $ y
          fun premise th =
            let val pair = HOLogic.dest_eq (HOLogic.dest_Trueprop (Thm.prop_of th))
            in if fastype_of (fst pair) = T then SOME (diff pair) else NONE end
            handle TERM _ => NONE
          val ps = map_filter premise prems
          val target = diff (lhs,rhs)
          fun subst A B U = if U = A then B else
            (case U of Type (n,ts) => Type (n,map (subst A B) ts) | _ => U)
          fun change A B = Term.map_types (subst A B)
          val lift = Thm.cterm_of c o change T HOLogic.intT
          val tm = lift target
          val SOME (entry as (thy,{dest_const,mk_const,conv,...})) = Semiring_Normalizer.match c tm
          val search = Groebner.ring_and_ideal_conv thy dest_const (mk_const (Thm.ctyp_of_cterm tm))
            (conv c) (Semiring_Normalizer.semiring_normalize_wrapper c entry)
          val norm = Semiring_Normalizer.semiring_normalize_conv c
          val sides = Conv.combination_conv (Conv.arg_conv norm) norm
          fun candidate k =
            let
              val scaled = bin @{const_name times} $ HOLogic.mk_number T k $ target
              val scaled_tm = lift scaled
              val coeffs = map (change HOLogic.intT T o Thm.term_of)
                (#simple_ideal search (map lift ps) scaled_tm Thm.term_ord)
              val sum = fold (fn (q,p) => fn z => bin @{const_name plus} $
                (bin @{const_name times} $ q $ p) $ z) (coeffs ~~ ps) (HOLogic.mk_number T 0)
              val eq = HOLogic.mk_Trueprop (HOLogic.mk_eq (scaled,sum))
              val cert = Goal.prove c [] [] eq (fn {context,...} =>
                CONVERSION (Conv.arg_conv sides) 1 THEN resolve_tac context [@{thm refl}] 1)
            in (k,scaled,cert) end
          fun find_candidate k =
            if k > 2 then error "no integer ideal certificate"
            else candidate k handle TERM _ => find_candidate (k + 1)
                              | ERROR _ => find_candidate (k + 1)
          val (scale,scaled,cert) = find_candidate 1
          val scaledZero = HOLogic.mk_Trueprop (HOLogic.mk_eq (scaled,HOLogic.mk_number T 0))
          val scaledFact = Goal.prove c [] [] scaledZero
            (fn {context,...} => Method.insert_tac context (cert :: prems) 1 THEN asm_full_simp_tac context 1)
          fun nnd_prem th =
            let
              val p = HOLogic.dest_Trueprop (Thm.prop_of th)
            in case p of
                 Const (@{const_name All}, _) $ Abs (_, nt, body) =>
                   nt = HOLogic.natT andalso
                   (case body of Const (@{const_name All}, _) $ Abs (_, xt, _) => xt = T | _ => false)
               | _ => false
            end
            handle TERM _ => false
          val goalEq = HOLogic.mk_Trueprop (HOLogic.mk_eq (lhs,rhs))
          val cancel = if scale = 1 then
            Goal.prove c [] [] goalEq
              (fn {context,...} => Method.insert_tac context [scaledFact] 1 THEN asm_full_simp_tac context 1)
          else
            let
              val SOME nnd = get_first (fn th => if nnd_prem th then SOME th else NONE) prems
              fun specialize th t =
                Drule.infer_instantiate' c [NONE, SOME (Thm.cterm_of c t)] @{thm spec} OF [th]
              val natScale = HOLogic.mk_number HOLogic.natT scale
              val nndAtK = Simplifier.full_simplify c (specialize nnd natScale)
              val nndAt = specialize nndAtK target
            in Goal.prove c [] [] goalEq (fn {context,...} =>
              Method.insert_tac context [nndAt,scaledFact] 1 THEN asm_full_simp_tac context 1) end
          in Method.insert_tac c (cancel :: prems) 1 THEN
            asm_full_simp_tac c 1
          end
        end
    in SIMPLE_METHOD' (Subgoal.FOCUS prove ctxt) end)
\<close>
method_setup bridge_simp = \<open>
  Scan.succeed (fn ctxt =>
    SIMPLE_METHOD' (SOLVED' (asm_full_simp_tac ctxt)))
\<close>
lemma l0: "(((\<forall>n::nat. ((of_nat n::'r::comm_ring_1) = (0::'r::comm_ring_1) \<longrightarrow> n = 0)) \<longrightarrow> (\<forall>x3::'r::comm_ring_1. (\<forall>x4::'r::comm_ring_1. ((((x3 + x4) + (x3 * x4)) = (0::'r::comm_ring_1)) \<longrightarrow> ((((((x3 + (x3 * x4)) - (((2::'r::comm_ring_1) * x3) * (x4 ^ (2::nat)))) + (x3 * (x4 ^ (4::nat)))) + ((x3 ^ (2::nat)) * (x4 ^ (4::nat)))) = (0::'r::comm_ring_1)) \<longrightarrow> (((((x4 + ((2::'r::comm_ring_1) * (x4 ^ (2::nat)))) - (x4 ^ (3::nat))) - ((2::'r::comm_ring_1) * (x4 ^ (4::nat)))) + (x4 ^ (5::nat))) = (0::'r::comm_ring_1))))))) \<and> (False \<longrightarrow> (\<forall>x3::unit. (\<forall>x4::unit. ((() = ()) \<longrightarrow> ((() = ()) \<longrightarrow> (() = ())))))))"
  by (rule conjI; (intro allI impI; (bridge_simp | bridge_ideal)))
ML \<open>if null (Thm_Deps.all_oracles @{thms l0}) then () else error "oracle dependency: l0"\<close>
lemma l1: "(((\<forall>n::nat. ((of_nat n::'r::comm_ring_1) = (0::'r::comm_ring_1) \<longrightarrow> n = 0)) \<longrightarrow> (\<forall>x3::'r::comm_ring_1. (\<forall>x4::'r::comm_ring_1. (\<forall>x5::'r::comm_ring_1. (((x3 * ((x3 + x4) + (x3 * x4))) = (0::'r::comm_ring_1)) \<longrightarrow> (((x3 * ((((x3 + (x3 * x4)) - (((2::'r::comm_ring_1) * x3) * (x4 ^ (2::nat)))) + (x3 * (x4 ^ (4::nat)))) + ((x3 ^ (2::nat)) * (x4 ^ (4::nat))))) = (0::'r::comm_ring_1)) \<longrightarrow> (((x3 * x5) = (1::'r::comm_ring_1)) \<longrightarrow> (((((x4 + ((2::'r::comm_ring_1) * (x4 ^ (2::nat)))) - (x4 ^ (3::nat))) - ((2::'r::comm_ring_1) * (x4 ^ (4::nat)))) + (x4 ^ (5::nat))) = (0::'r::comm_ring_1))))))))) \<and> (False \<longrightarrow> (\<forall>x3::unit. (\<forall>x4::unit. (\<forall>x5::unit. ((() = ()) \<longrightarrow> ((() = ()) \<longrightarrow> ((() = ()) \<longrightarrow> (() = ())))))))))"
  by (rule conjI; (intro allI impI; (bridge_simp | bridge_ideal)))
ML \<open>if null (Thm_Deps.all_oracles @{thms l1}) then () else error "oracle dependency: l1"\<close>
lemma l2: "((\<forall>x2::'r::comm_ring_1. (\<forall>x3::'r::comm_ring_1. ((((x2 + x3) + (x2 * x3)) = (0::'r::comm_ring_1)) \<longrightarrow> ((((((x2 + (x2 * x3)) - (((2::'r::comm_ring_1) * x2) * (x3 ^ (2::nat)))) + (x2 * (x3 ^ (4::nat)))) + ((x2 ^ (2::nat)) * (x3 ^ (4::nat)))) = (0::'r::comm_ring_1)) \<longrightarrow> (((((x3 + ((2::'r::comm_ring_1) * (x3 ^ (2::nat)))) - (x3 ^ (3::nat))) - ((2::'r::comm_ring_1) * (x3 ^ (4::nat)))) + (x3 ^ (5::nat))) = (0::'r::comm_ring_1)))))) \<and> (\<forall>x2::unit. (\<forall>x3::unit. ((() = ()) \<longrightarrow> ((() = ()) \<longrightarrow> (() = ()))))))"
  by (rule conjI; (intro allI impI; (bridge_simp | bridge_ideal)))
ML \<open>if null (Thm_Deps.all_oracles @{thms l2}) then () else error "oracle dependency: l2"\<close>
lemma l3: "((\<forall>x2::'r::comm_ring_1. (\<forall>x3::'r::comm_ring_1. (\<forall>x4::'r::comm_ring_1. (((x2 * ((x2 + x3) + (x2 * x3))) = (0::'r::comm_ring_1)) \<longrightarrow> (((x2 * ((((x2 + (x2 * x3)) - (((2::'r::comm_ring_1) * x2) * (x3 ^ (2::nat)))) + (x2 * (x3 ^ (4::nat)))) + ((x2 ^ (2::nat)) * (x3 ^ (4::nat))))) = (0::'r::comm_ring_1)) \<longrightarrow> (((x2 * x4) = (1::'r::comm_ring_1)) \<longrightarrow> (((((x3 + ((2::'r::comm_ring_1) * (x3 ^ (2::nat)))) - (x3 ^ (3::nat))) - ((2::'r::comm_ring_1) * (x3 ^ (4::nat)))) + (x3 ^ (5::nat))) = (0::'r::comm_ring_1)))))))) \<and> (\<forall>x2::unit. (\<forall>x3::unit. (\<forall>x4::unit. ((() = ()) \<longrightarrow> ((() = ()) \<longrightarrow> ((() = ()) \<longrightarrow> (() = ()))))))))"
  by (rule conjI; (intro allI impI; (bridge_simp | bridge_ideal)))
ML \<open>if null (Thm_Deps.all_oracles @{thms l3}) then () else error "oracle dependency: l3"\<close>
end
