# Ascend CI — Critical 告警清单

> 数据来源：`ascend-ci-deployment/monitoring/config-for-infra-cn4-x86-common-cluster/`
> 的 `prometheus-rules.yaml`（62 条规则：56 条 critical + 6 条 warning）+
> `alertmanager-config-secret.yaml`（路由）。
> 本文档仅收录 **severity: critical** 的 56 条告警；6 条 warning 级
> （`NodeDiskTight`、`NodeDiskPressureConfirmed`、`KubeJobFailed`、
> `AlertDeliverySLOBreach`、`NPUSmallJobWaitTooLong`、`NPUNodeIdleTooLong`）
> 不在本文范围。
>
> 另有专项规则文件 `buildkitd-rules.yaml`（镜像构建，责任人：whjnbm）、
> `git-cdn-rules.yaml`、`squid-rules.yaml`、`jenkins-exporter-rules.yaml`
> （各自独立接收组），其 critical 告警不在本文范围。
>
> 部署集群：CN4 监控集群（`infra-monitoring` namespace），经 remote-write /
> Pushgateway 汇聚各业务集群指标统一判定。

## 通知路由说明（Alertmanager）

| 路由 | 收件人 | 命中规则 | 重复提醒 |
|------|--------|---------|---------|
| `Buildkit.*` | buildkit-email | buildkitd 构建集群 | 默认 3h |
| `GitCdn.*` | git-cdn-email | git-cdn 代码缓存 | 默认 3h |
| `AlertmanagerFailedToSendAlerts` / `AlertmanagerClusterFailedToSendAlerts` / `AlertmanagerConfigSyncFailed` | zhangyang-email | 告警通道自身 | 12h |
| `cluster=guiyang-006` | blackhole | 该集群全部告警（Buildkit/GitCdn 除外） | — |
| `NodeFilesystem.*` + `device=~".*sfsturbo.*"` | blackhole | host 直挂 SFS 与 SharedDisk 重复项 | — |
| `NPUNodeIdleTooLong` | datastat-email | NPU 闲置（仅工作日 9:00–22:00） | 默认 3h |
| `NPUMetricTotalUsedCountMissing` / `NPUMetricTotalMissing` | datastat-email | NPU 指标漏报 | 默认 3h |
| `NPU8Card.*` / `NPUSmall.*` / `NPUQueue.*` | yinyulin-email | NPU 排队类 | 默认 3h |
| `Squid.*` | squid-email | Squid 代理 | 默认 3h |
| `severity=warning` | blackhole | 全部 warning | — |
| `*ProbeStale` | zhangyang-email | 拨测停推类 | 24h（首次即时） |
| `SharedDisk.*` | zhangyang-email | 共享盘水位 / 挂载类 | 4h（首次即时） |
| `RunnerUpdateAvailable` / `RunnerVersionExpiring` | zhangyang-email | runner 版本类 | 4h（首次即时） |
| 开源组集群（hk-001/guiyang-001/guiyang-003~005/cn12-001/ascend-mind-third-ci） | dev-email | 其余 critical，`continue: true` 可再匹配下游 | 默认 3h |
| `guiyang-002` / `guiyang-001` / `wlcb-001` | yinyulin-email | NPU 组（guiyang-001 与 dev-email 双发） | 默认 3h |
| 其余 critical（默认路由） | zhangyang-email | 兜底 | 默认 3h |

- `guiyang-006` 全量进黑洞不外发；`wlcb-001`、`guiyang-002` 的 critical 归 yinyulin-email。
- 主题带 `[SEVERITY][cluster] AlertName`（闲置告警无 cluster 时用 project），
  `send_resolved: true`（恢复发 RESOLVED）。
- 默认路由根：`group_by: [cluster, alertname]`，`group_wait 10s / group_interval 1h / repeat_interval 3h`。
- 抑制规则：同集群同 pod 的 `ListenerCrashLooping` 在响时，抑制 `ListenerLoopStalled`
  （`equal: [cluster, pod]`）。

---

## 一、GitHub / 连通性拨测类(责任人：chenqi49，张扬）

| 告警名 | 触发条件 | for | 通知路由 |
|--------|---------|-----|---------|
| GitHubProxyUnreachable | 国内集群走 git 代理 clone 失败（`cluster!="hk-001"`，`path="proxy"`）。拨测目标为 git-cdn（`git-cdn-service.git-cdn.svc.cluster.local:8000`），`proxy` 为中性 label 名 | 10m | 按集群（dev-email / 默认） |
| GitHubDirectUnreachable | hk-001 直连 GitHub clone 失败（`path="direct"`） | 10m | dev-email（hk-001） |
| GitHubUnreachable | 直连 + 代理（git-cdn）两条路径均失败（`path="any"`，escalation） | 10m | 按集群 |
| GitHubProbeMissing | `github_probe_success{path="any"}` 全集群消失（Pushgateway/CronJob 挂） | 10m | zhangyang-email（cluster=center） |
| GitHubStatusOutage | GitHub 官方状态页事故等级 major/critical（indicator≥2） | 10m | 按集群 |
| GitHubStatusComponentDegraded | 状态页任一分项 degraded/partial_outage/major_outage（component≥1） | 5m | 按集群 |
| GitHubStatusProbeStale | 状态页拨测停推（`push_time_seconds{job=github_status}`>900s） | 5m | zhangyang-email（*ProbeStale，24h） |
| GitHubStatusPageUnreachable | 所有集群都拉不到状态页（`max(github_status_check_ok)==0`） | 10m | zhangyang-email（cluster=center） |
| GitHubStatusIncidentOpen | 状态页有未解决 incident（`open_incidents>0`，indicator=none 也兜底） | 10m | 按集群 |

## 二、Runner / CI 执行类（责任人：文浪，张扬）

| 告警名 | 触发条件 | for | 通知路由 |
|--------|---------|-----|---------|
| RunnerCrashLooping | 10m 内 >10 个生命周期 <30s 的 runner pod（崩溃循环，正常基线 ≤2） | 5m | 按集群 |
| RunnerPodPendingTooLong | 单个 runner pod 未调度（`node=""`）>1800s | 5m | 按集群 |
| WorkflowPodPendingTooLong | CI namespace 内非 runner pod（job pod / 多机编排 pod）未调度 >15m（Pod 创建>600s） | 5m | 按集群 |
| RunnerPodStartFailed | CI namespace 容器 ImagePullBackOff/ErrImagePull/CrashLoopBackOff/ContainerCreating，且 pod 创建 >15m | 5m | 按集群 |
| RunnerInvalidImageName | CI namespace 容器 InvalidImageName（须人工改名，不自愈） | 5m | 按集群 |
| WorkflowRunTooLong | `-workflow` pod 纯执行时长 >2.5h | 5m | 按集群 |
| ListenerCrashLooping | arc-systems listener 15m 内重建 >8 次（~2 分钟一次） | 5m | 按集群 |
| ListenerZombieRunners | scale set 空闲 runner 高于 minRunners 且在册账本顶满（assigned≥registered、registered≥idle+busy），僵尸占位卡派单 | 15m | 按集群 |
| ListenerLoopStalled | listener 决策循环心跳消失（`listener_loop_active==0`，pod Running 但 broker 长轮询挂死） | 12m | 按集群（同 pod CrashLooping 时被抑制） |
| RunnerUpdateAvailable | actions/runner 落后于 GitHub 最新 release（`runner_version_update_available==1`） | 10m | zhangyang-email（4h） |
| RunnerVersionExpiring | 最新 release 已发布 >58 天且仍有 runner 未升级（距 63 天强制截止不足 5 天） | 10m | zhangyang-email（4h） |

## 三、NPU 资源类（掉卡 / 排队 / 指标漏报）（掉卡责任人：张扬）

| 告警名 | 触发条件 | for | 通知路由 |
|--------|---------|-----|---------|
| NPUCardDropped | 节点 NPU `capacity - allocatable > 0`（掉卡） | 20m | 按集群 |
| NPU8CardJobWaitTooLong | 8 卡 NPU 任务排队 >10m（`ci_job_max_wait_seconds{npu_cards=8}`） | 5m | yinyulin-email |
| NPU8CardJobQueueStorm | ≥5 个 8 卡任务同时排队（`ci_job_pending_count{npu_cards=8}>=5`） | 5m | yinyulin-email |
| NPUQueueProbeStale | 排队拨测停推（`push_time_seconds{npu_queue_monitor}`>900s） | 5m | yinyulin-email |
| NPUMetricTotalUsedCountMissing | `custom_npu_total_used_count` 逐节点/项目漏报（6h 内曾上报、近 5m 无点）或全局缺失（absent 兜底） | 5m | datastat-email |
| NPUMetricTotalMissing | `custom_npu_total` 逐节点/项目漏报（exporter 掉线）或全局缺失 | 5m | datastat-email |

## 四、存储 / 证书 / 成本 / 安全类（责任人：许广跃，张扬）

### 共享存储 / SFS Turbo

| 告警名 | 触发条件 | for | 通知路由 |
|--------|---------|-----|---------|
| SharedDiskHighUsage | SFS Turbo 剩余容量不足：总容量 <10TiB 时剩余 <10%，或总容量 ≥10TiB 时剩余 <1TiB | 5m | zhangyang-email（SharedDisk.*，4h） |
| SharedDiskMountFailed | 共享盘挂载探测失败（`shared_disk_mount_ok==0`，水位失明） | 5m | zhangyang-email（SharedDisk.*，4h） |
| SfsTurboDiskProbeStale | SFS 盘拨测停推（`push_time_seconds{sfs_turbo_disk}`>2700s，容忍丢 3 轮） | 5m | zhangyang-email（*ProbeStale，24h） |
| SfsTurboCesProbeStale | SFS Turbo CES 拨测停推（`push_time_seconds{sfs_turbo_ces}`>1800s，容忍丢 6 轮） | 5m | zhangyang-email（*ProbeStale，24h） |
| SfsTurboCesUnreachable | SFS Turbo CES 查询连续失败（`min by(cluster)(sfs_turbo_ces_up)==0`：region 标签缺失 / IAM 403 / CES 非 2xx） | 15m | 按集群 |
| CesBandwidthProbeStale | CES 公网带宽采集停推（`push_time_seconds{ces_bandwidth}`>900s，全局单实例） | 5m | zhangyang-email（*ProbeStale，24h） |

### 证书 / 成本 / 安全

| 告警名 | 触发条件 | for | 通知路由 |
|--------|---------|-----|---------|
| CertExpiring | TLS 证书 <30 天到期（`0 <= cert_expiry_days < 30`） | 1h | 按集群 |
| CertProbeFailed | 探测不到端点证书（`cert_probe_ok==0`） | 10m | 按集群 |
| CloudAccountLowBalance | 华为云余额 <¥1000（BSS 可达才报，避免 -1 误报） | 10m | 按集群 |
| CloudAccountUnreachable | 华为云 BSS API 不可达（`min(cloud_account_reachable)==0`） | 10m | 按集群 |
| SAExcessiveClusterAdmin | cluster-admin 绑定 SA >10 个 | 5m | 按集群 |
| SAAuditAPIUnreachable | SA 审计 CronJob 无法访问 K8s API（`sa_audit_api_reachable==0`） | 5m | 按集群 |

### 中心 Prometheus / EVS 容量

| 告警名 | 触发条件 | for | 通知路由 |
|--------|---------|-----|---------|
| PrometheusStorageHighUsage | 中心 Prometheus TSDB blocks+WAL+head chunks+WBL 合计 >160GiB（200GiB PVC 的 80%） | 30m | zhangyang-email（默认） |
| PrometheusStorageMetricsMissing | `prometheus_tsdb_storage_blocks_bytes` 连续缺失（容量告警失明） | 15m | zhangyang-email（默认） |
| EvsDiskUsageHigh | 华为云 EVS 盘使用率 >80%（`huaweicloud_evs_disk_used_percent`） | 15m | 按集群 |
| EvsDiskWillFillSoon | 按近 6h 趋势线性外推，EVS 盘 6h 内将写满（>100%） | 30m | 按集群 |
| EvsCesUnreachable | EVS 容量采集连续失败（`min by(cluster)(huaweicloud_evs_ces_up)==0`） | 15m | 按集群 |
| EvsDiskCesNoData | 整体采集成功但单块 EVS 盘无使用量数据（`huaweicloud_evs_disk_ces_up==0` 且集群 `huaweicloud_evs_ces_up==1`） | 30m | 按集群 |
| EvsCapacityJobFailed | evs-capacity CronJob 产生 Failed Job | 5m | 按集群 |
| EvsCesProbeStale | EVS 容量采集超 30m 未推送（或部署后 1h 内从未推送） | 0 | zhangyang-email（*ProbeStale，24h） |

## 五、基础设施服务 / 拨测自诊断

| 告警名 | 触发条件 | for | 通知路由 | 责任人|
|--------|---------|-----|---------|-------|
| NginxPodDown | nginx 系 namespace pod NotReady 或 ImagePull/CrashLoop（排除 Succeeded 一次性 pod） | 10m | 按集群 | 文浪， 张扬|
| InfraServiceCrashLooping | vault / smart-git-proxy / git-cdn / squid / buildkitd / liqo / lws / npu-exporter / secrets-manager / sfs-local / keda / volcano / argus / arc-fedsched 等容器崩溃循环或拉取失败 | 10m | 按集群 |chenqi49，李超然|
| NginxConfDrift | nginx-pypi-cache 配置漂移（`nginx_conf_drift!=0`：live 与 Git 基线不一致或 CM 缺失） | 10m | 按集群 |chenqi49，文浪|
| NginxErrorLogCritOrEmerg | nginx error.log 30m 内出现 crit/emerg 级日志（窗口峰值 ≥2 行） | 5m | 按集群 |文浪， 张扬|
| NginxErrorLogErrorHigh | nginx error.log 每 2m 窗口 error 级 >5 行且请求率 >0.02/s（回源降级但客户端无感） | 15m | 按集群 |文浪， 张扬|
| NginxUpstreamP99High | nginx-pypi-cache 回源请求 >30s 占比 >1% | 15m | 按集群 |文浪， 张扬|
| CacheEgressRealErrorsHigh | nginx-pypi-cache 回源 5xx 占比 >1% 且总请求率 >0.5/s | 15m | 按集群 |文浪， 张扬|
| CacheEgressPushStale | cache_egress 拨测停推（`push_time_seconds{cache_egress}`>600s，容忍丢 5 轮） | 5m | 按集群 |文浪， 张扬|
| ProbeJobFailed | monitoring namespace 拨测 Job 最近 30m 内 Failed（backoff 用尽或超 deadline） | 5m | 按集群 |张扬|
| ProbeStale | 任一拨测指标超期未更新（github 10m / sfs_turbo_disk 20m / cloud_account·sa·nginx_conf_drift 2h / cert 25h / runner 30h / listener_loop 20m 兜底总检） | 5m | zhangyang-email（*ProbeStale，24h） |张扬|

---

统计：critical 共 **56 条**（连通性 9 + Runner/CI 11 + NPU 6 + 存储/证书/成本/安全 20 + 基础设施/自诊断 10）。