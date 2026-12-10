FROM debian:trixie-slim@sha256:8aa5a7bf5a1955bddbe7d74fcdd0b91ab30e74362a8b73af672b0481b35b44a0
RUN apt-get update \
    && apt-get install -y --no-install-recommends bubblewrap=0.12.0-1~deb13u1 ca-certificates git \
    && rm -rf /var/lib/apt/lists/* \
    && mkdir -p /run/user /project
